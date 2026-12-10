import HigherDimensions.Modules.Certificate.Code.Format
import HigherDimensions.Polytopes.cell24.Code.Charts

/-!
# Example: one root of the 24-cell's certificate

Root 213 of the 24-cell's atlas (`cell24.Proof.chartData.atlasRoot 213`) is the box
`[1/8, 1/4] × [0, 1/8] × [1/8, 1/4] × [5/8, 3/4] × [-1, 0] × [0, 1]` of the polar chart of face 0.
Its certificate (from a local solve of the roots 195 to 218 with the current `nopert4`) halves the
box once, in variable 5, and closes both halves by `trace` leaves: symmetries 1017 and 821 of the
24-cell's table lower the trace there. The Rust exporter (`code/nopert4/examples/lean_export.rs`)
writes it as the record `root213`, 30 characters of 7 bits each (layout in `Code/Format.lean`):

    1 1 00111                             chart kind: tag 0 polar, face 0; 6 variables (`gamma`)
    0000010 00001011 0000010 00001001 …   the box, `dyadic`s m e: lo 1 -3 (1/8), hi 1 -2 (1/4), …
    0 101 1 01 01111111001 1 01 01100110101   the tree: split 5; trace 1017; trace 821

then zero bits to a byte. A chunk prefixes its records with the header `CRT1`, `nat6` first root,
`nat6` count (`Code/Chunk.lean`): here `chunk213`, the one-root chunk of root 213.

The leaf check (`checkRoot`, the checker's) is not run here: `atlasOnly` checks only that the record
decodes and that its chart and box are the atlas's. Not imported by the proof.
-/

namespace Nieuwland.HigherDimensions.Certificate.Examples

open Check Charts

/-- Root 213's record. -/
def root213 : String :=
  "g\x02\x05A\x02 \x00\x02\x05A\x02`A\x10h\x16\x0a\x04A@\x00\x00\x00\x00 \x0b/s,j"

/-- A tree's shape as text: the split variables and the leaves' kinds. -/
def treeText : Tree Zone → String
  | .leaf (.loop fs _) => s!"loop of {fs.size - 1} links"
  | .leaf (.trace g) => s!"trace {g}"
  | .leaf .outside => "outside"
  | .leaf (.covered _) => "covered"
  | .split v lo hi => s!"split {v} ({treeText lo}) ({treeText hi})"

/-- A box as text, its intervals as `lo hi` with dyadics `m 2^e` written `mpe`. -/
def boxText (b : Box) : String :=
  let dy : Dyadic → String := fun
    | .zero => "0"
    | .ofOdd n k _ => s!"{n}p{-k}"
  ", ".intercalate ((List.finRange 6).map fun i => s!"{dy (b.lo i)} {dy (b.hi i)}")

/-- The record decodes to the polar chart of face 0, the box above, and one halving in variable 5
with two `trace` leaves; nothing is left after it (but the padding). -/
example : (decodeString (do let r ← getRecord; align; let e ← atEnd; pure (r, e)) root213).map
    (fun (r, e) => (r.kind, boxText r.box, treeText r.tree, e)) =
    some (.polar 0, "1p-3 1p-2, 0 1p-3, 1p-3 1p-2, 5p-3 3p-2, -1p0 0, 0 1p0",
      "split 5 (trace 1017) (trace 821)", true) := by
  decide +kernel

/-- The step of `checkChunk` without the leaf check: the record's chart and box must be the
atlas's. -/
def atlasOnly : Nat → Dec Bool :=
  recordStep cell24.Proof.chartData.atlasRoot fun _ _ _ => true

/-- The one-root chunk of root 213: the header (`CRT1`, `nat6` 213, `nat6` 1), then the record. -/
def chunk213 : String :=
  "CRT1\x11*\x04" ++ root213

/-- Root 213's record has the atlas's chart and box (compiled code; the atlas is long to compute
in the kernel). -/
theorem chunk213_atlas : checkChunk magicCRT1 atlasOnly 213 214 chunk213 = true := by
  native_decide

/-- Root 213's record without its last character. -/
def root213cut : String :=
  "g\x02\x05A\x02 \x00\x02\x05A\x02`A\x10h\x16\x0a\x04A@\x00\x00\x00\x00 \x0b/s,"

/-- Root 213's record with its first character `g` (`1100111`) changed to `G` (`1000111`). -/
def root213G : String :=
  "G\x02\x05A\x02 \x00\x02\x05A\x02`A\x10h\x16\x0a\x04A@\x00\x00\x00\x00 \x0b/s,j"

/-- The record as root 212's fails (another box), and so do the chunk without the record's last
character (it ends inside the record) and the one with `G` (another chart kind). -/
theorem chunk213_rejects :
    checkChunk magicCRT1 atlasOnly 212 213 ("CRT1\x11(\x04" ++ root213) = false ∧
    checkChunk magicCRT1 atlasOnly 213 214 ("CRT1\x11*\x04" ++ root213cut) = false ∧
    checkChunk magicCRT1 atlasOnly 213 214 ("CRT1\x11*\x04" ++ root213G) = false := by
  native_decide

end Nieuwland.HigherDimensions.Certificate.Examples
