#!/usr/bin/env python3
"""Audit the 24-cell's built certificate modules (lean_lib `cell24Certificates`).

    audit.py MANIFEST DIR CHECK DATA

MANIFEST  the chunks' manifest (`lean_export chunks`); DIR: the modules' directory
          (`<tree>/Certificates/cell24`, the tree being a lean-new/HigherDimensions: the shared one or
          assemble.sh's private one), built; CHECK: `full` or `stub`, as for
          `gen_modules.py`; DATA: `data` (check DIR/data against the manifest) or `no-data` (the
          assembly from compiled chunk oleans, whose data never enter the soundness argument: any
          data that passes `checkChunk` proves its theorem)

1. The module sources in DIR are exactly what `gen_modules.py` writes for MANIFEST and CHECK (no
   chunk edited by hand, none added; an axiom typed into a chunk module would pass step 3).
2. With `data`: every chunk's data has the manifest's size and SHA-256.
3. `Modules/Certificate/Audit.lean`'s `audit` on the result (`cell24.isNopert` of
   `Polytopes/cell24/Result` where the chunks cover the whole atlas, that is `All` proves
   `allRootsOK`, else `rootsOK` of `All`): the axioms are Lean's three and one `native_decide` axiom per chunk
   theorem of the expected shape, the code is plain, no other axiom, Code-only imports; and the
   chunk axioms' ranges are the manifest's, in order.

`lean` and `LEAN_PATH`: the environment's if `LEAN_PATH` is set (a VM), else Lake's. Prints the
summary; exit 1 on any finding.
"""
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MOD = "HigherDimensions.Certificates.cell24"
NS = "Nieuwland.HigherDimensions.Certificates.cell24"


def fail(msg):
    print(f"audit: FAIL: {msg}")
    sys.exit(1)


def main():
    if len(sys.argv) != 5 or sys.argv[3] not in ("full", "stub") or sys.argv[4] not in ("data", "no-data"):
        sys.exit(__doc__)
    man, d, check = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
    HD = d.resolve().parents[1]  # the tree: DIR is <tree>/Certificates/cell24
    rows = [line.split("\t") for line in man.read_text().splitlines()]
    # 1. sources
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable, str(HERE / "gen_modules.py"), str(man), tmp, check], check=True,
                       capture_output=True)
        want = {p.relative_to(tmp): p.read_bytes() for p in Path(tmp).rglob("*.lean")}
    have = {p.relative_to(d): p.read_bytes() for p in d.rglob("*.lean")}
    if set(have) != set(want):
        fail(f"modules {sorted(map(str, set(have) ^ set(want)))[:5]} differ from the generator's set")
    for p in want:
        if have[p] != want[p]:
            fail(f"{p} is not the generator's")
    # 2. data
    for n, lo, hi, size, leaves, sha in rows if sys.argv[4] == "data" else []:
        b = (d / "data" / f"chunk-{int(n):04d}.dat").read_bytes()
        if len(b) != int(size) or hashlib.sha256(b).hexdigest() != sha:
            fail(f"chunk {n}'s data is not the manifest's")
    # 3. the axioms
    whole = any(line.startswith("theorem allRootsOK") for line in (d / "All.lean").read_text().splitlines())
    result = "Nieuwland.HigherDimensions.cell24.isNopert" if whole else f"{NS}.rootsOK"
    top = "HigherDimensions.Polytopes.cell24.Result" if whole else f"{MOD}.All"
    step = "Nieuwland.HigherDimensions.cell24.Code.step" if check == "full" else f"{NS}.stubStep"
    ns = "Nieuwland.HigherDimensions.Certificate."
    src = f"""import {top}
import HigherDimensions.Modules.Certificate.Audit
open Nieuwland.HigherDimensions.Certificate

def spec : AuditSpec where
  result := `{result}
  projects := [`HigherDimensions]
  chunks := `{MOD}.Chunks
  checkChunk := `{ns}checkChunk
  magic := `{ns}magicCRT1
  step := `{step}

#eval show Lean.CoreM Unit from do
  for c in ← audit spec do IO.println s!"chunk {{c.lo}} {{c.hi}} {{c.bytes}} {{c.axiomName}}"
"""
    env = dict(os.environ)
    lean = "lean"
    if "LEAN_PATH" not in env:
        env["LEAN_PATH"] = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=HD, capture_output=True,
                                          text=True, check=True).stdout.strip()
    elif "LEAN" in env:
        lean = env["LEAN"]
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "AuditRun.lean"
        f.write_text(src)
        r = subprocess.run([lean, str(f)], cwd=HD, env=env, capture_output=True, text=True)
    out = r.stdout + r.stderr
    if r.returncode != 0:
        fail(out.strip()[-2000:])
    got = [line.split() for line in out.splitlines() if line.startswith("chunk ")]
    exp = [(int(lo), int(hi), int(size)) for _, lo, hi, size, _, _ in rows]
    if [(int(a), int(b), int(c)) for _, a, b, c, _ in got] != exp:
        fail(f"the chunk axioms' ranges {[(g[1], g[2]) for g in got][:5]}… are not the manifest's")
    print(f"audit: ok: {result}: Lean's axioms and {len(got)} chunk axioms (roots {exp[0][0]}..{exp[-1][1] - 1}, "
          f"{sum(e[2] for e in exp)} bytes), sources as generated"
          + (", data as in the manifest" if sys.argv[4] == "data" else ""))


if __name__ == "__main__":
    main()
