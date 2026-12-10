#!/usr/bin/env python3
"""The certificates of the polytopes of HigherDimensions: one archive per polytope, checked against
its manifest.

    python3 scripts/certificates.py fetch NAME [--source SRC]
    python3 scripts/certificates.py status NAME
    python3 scripts/certificates.py pack NAME --out DIR
    python3 scripts/certificates.py manifest NAME

Run from HigherDimensions/. NAME: a polytope with a certificate (`cell24`); its pieces are the files
below `Certificates/NAME/` (generated Lean modules and their data; for the 24-cell `All.lean`,
`Chunks/ChunkNNNN.lean` and `data/chunk-NNNN.dat`, 566 MB), too large for Git.
`Certificates/NAME/manifest.json`, which is in Git, names every piece (its path below
`Certificates/NAME/`) with its size and SHA-256. The release `certificates` of this repository
holds one archive per polytope, `HigherDimensions.NAME.tar.xz`, whose members are
`Certificates/NAME/<piece>`.

fetch: downloads the archive (with `gh` when it is installed and logged in, otherwise over HTTPS;
or from SRC, a directory or URL that holds it), unpacks it into a temporary directory under
`.lake/`, and moves the pieces into `Certificates/NAME/` only when the archive holds exactly the
manifest's files, each with its size and SHA-256. Pieces already in place that match are left
as they are.
status: whether the pieces in place are exactly the manifest's.
pack: writes the archive from the pieces in place, if they match (deterministic: in the
manifest's order, no times or owners).
manifest: writes `manifest.json` from the files in place (every file below `Certificates/NAME/`
but `manifest.json` and `manifest.tsv`, which are in Git).
"""
import argparse
import hashlib
import json
import lzma
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
REPO, TAG = "bence-hervay/nopert-nieuwland-lean", "certificates"
KEEP = {"manifest.json", "manifest.tsv"}
CHUNK = 1 << 20


def cert_dir(name):
    if not re.fullmatch(r"[A-Za-z0-9_]+", name):
        sys.exit(f"{name}: not a polytope's name")
    return ROOT / "Certificates" / name


def asset(name):
    return f"HigherDimensions.{name}.tar.xz"


def pieces(name):
    m = cert_dir(name) / "manifest.json"
    if not m.is_file():
        sys.exit(f"{name}: no {m.relative_to(ROOT)}")
    return json.loads(m.read_text())["pieces"]


def sha256(f):
    h = hashlib.sha256()
    with open(f, "rb") as fh:
        while b := fh.read(CHUNK):
            h.update(b)
    return h.hexdigest()


def in_place(name):
    """The files below `Certificates/NAME/` other than the manifests, as paths relative to it."""
    d = cert_dir(name)
    return sorted(p.relative_to(d).as_posix() for p in d.rglob("*") if p.is_file() and p.relative_to(d).as_posix()
                  not in KEEP)


def problems(name):
    """What keeps the files in `Certificates/NAME/` from being exactly the manifest's pieces."""
    d, out = cert_dir(name), []
    for p in pieces(name):
        f = d / p["file"]
        if not f.is_file():
            out.append(f"{p['file']}: missing")
        elif f.stat().st_size != p["bytes"] or sha256(f) != p["sha256"]:
            out.append(f"{p['file']}: not the manifest's")
    extra = set(in_place(name)) - {p["file"] for p in pieces(name)}
    out += [f"{f}: not in the manifest" for f in sorted(extra)]
    return out


def download(name, source, into):
    """The archive of `name` as a file in `into`."""
    a = asset(name)
    dst = into / a
    if source and not source.startswith(("http://", "https://")):
        shutil.copyfile(Path(source) / a, dst)
        return dst
    if not source and shutil.which("gh"):
        r = subprocess.run(["gh", "release", "download", TAG, "--repo", REPO, "--pattern", a, "--dir", str(into),
                            "--clobber"], capture_output=True, text=True)
        if r.returncode == 0 and dst.exists():
            return dst
    url = f"{source.rstrip('/')}/{a}" if source else f"https://github.com/{REPO}/releases/download/{TAG}/{a}"
    with urllib.request.urlopen(url) as r, open(dst, "wb") as fh:
        shutil.copyfileobj(r, fh, CHUNK)
    return dst


def unpack(archive, name, into):
    """The archive's pieces into the directory `into` (as `into/<piece>`), refused unless they are
    exactly the manifest's (names, sizes, SHA-256)."""
    want = {f"Certificates/{name}/" + p["file"]: p for p in pieces(name)}
    seen = set()
    with tarfile.open(archive, "r:xz") as t:
        for m in t:
            p = want.get(m.name)
            if p is None or not m.isfile() or m.name in seen:
                raise ValueError(f"{archive.name}: {m.name!r} is not one of the manifest's pieces")
            seen.add(m.name)
            out_path = into / p["file"]
            out_path.parent.mkdir(parents=True, exist_ok=True)
            h, size = hashlib.sha256(), 0
            with t.extractfile(m) as src, open(out_path, "wb") as out:
                while b := src.read(CHUNK):
                    h.update(b)
                    size += len(b)
                    out.write(b)
            if size != p["bytes"] or h.hexdigest() != p["sha256"]:
                raise ValueError(f"{archive.name}: {p['file']} is not the manifest's (size or SHA-256)")
    if missing := sorted(set(want) - seen):
        raise ValueError(f"{archive.name}: {len(missing)} pieces missing, as {missing[0]}")


def fetch(name, source=None):
    if not problems(name):
        return f"{name}: {len(pieces(name))} pieces in place"
    d = cert_dir(name)
    work = ROOT / ".lake/certificates"
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        tmp = Path(tmp)
        archive = download(name, source, tmp)
        (tmp / "pieces").mkdir()
        unpack(archive, name, tmp / "pieces")
        for f in in_place(name):
            (d / f).unlink()
        for p in pieces(name):
            dst = d / p["file"]
            dst.parent.mkdir(parents=True, exist_ok=True)
            os.replace(tmp / "pieces" / p["file"], dst)
        size = archive.stat().st_size
    if bad := problems(name):
        raise ValueError(f"{name}: {bad[0]}")
    return f"{name}: {len(pieces(name))} pieces fetched and checked ({size / 1e6:.1f} MB archive)"


def pack(name, out):
    if bad := problems(name):
        raise ValueError(f"{name}: {bad[0]}")
    d = cert_dir(name)
    part = out / f"{asset(name)}.part"
    with lzma.open(part, "wb", preset=6) as z, tarfile.open(fileobj=z, mode="w", format=tarfile.PAX_FORMAT) as t:
        for p in pieces(name):
            info = tarfile.TarInfo(f"Certificates/{name}/" + p["file"])
            info.size, info.mode = p["bytes"], 0o644
            with open(d / p["file"], "rb") as fh:
                t.addfile(info, fh)
    part.rename(out / asset(name))
    return f"{name}: {len(pieces(name))} pieces, {(out / asset(name)).stat().st_size / 1e6:.1f} MB"


def write_manifest(name):
    d, ps = cert_dir(name), []
    for f in in_place(name):
        if PurePosixPath(f).is_absolute() or ".." in PurePosixPath(f).parts:
            sys.exit(f"{f}: not a piece's path")
        p = {"file": f, "bytes": (d / f).stat().st_size, "sha256": sha256(d / f)}
        if f.endswith(".lean"):
            p["imports"] = re.findall(r"^import (\S+)$", (d / f).read_text(), re.M)
        ps.append(p)
    (d / "manifest.json").write_text(json.dumps({"polytope": f"HigherDimensions/{name}", "pieces": ps}, indent=1)
                                     + "\n")
    return f"{name}: manifest.json, {len(ps)} pieces, {sum(p['bytes'] for p in ps)} bytes"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("command", choices=["fetch", "status", "pack", "manifest"])
    ap.add_argument("name")
    ap.add_argument("--source", help="fetch: a directory or URL holding the archive (default: the release)")
    ap.add_argument("--out", type=Path, help="pack: the directory for the archive")
    a = ap.parse_args()
    try:
        if a.command == "status":
            bad = problems(a.name)
            print(f"{a.name}: " + (f"{len(pieces(a.name))} pieces in place" if not bad
                                   else f"{len(bad)} problems, as {bad[0]}"))
            sys.exit(1 if bad else 0)
        if a.command == "manifest":
            print(write_manifest(a.name))
        elif a.command == "pack":
            if not a.out:
                sys.exit("pack needs --out DIR")
            a.out.mkdir(parents=True, exist_ok=True)
            print(pack(a.name, a.out))
        else:
            print(fetch(a.name, a.source))
    except (ValueError, OSError, tarfile.TarError, lzma.LZMAError) as e:
        print(f"FAILED {a.name}: {e}")
        sys.exit(1)


if __name__ == "__main__":
    main()
