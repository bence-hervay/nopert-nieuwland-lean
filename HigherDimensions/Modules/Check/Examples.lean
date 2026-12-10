import HigherDimensions.Modules.Check.Code.Leaf
import HigherDimensions.Polytopes.cell24.Code.Charts
import HigherDimensions.Polytopes.cell24.Code.Tables

/-!
# Examples of the checker's steps (toy data, kernel-checked)

Not imported by any proof. Every `example` here is checked by the kernel (`decide`, `rfl`), except
the last section's two theorems (names ending in `_native`), which run compiled code
(`native_decide`).

- **Halving**: a cell and its two halves.
- **A link**: with the identity pose (constant maps `N = I`, `D = 1`), a fixed witness in the
  triangle between two adjacent facets of the 24-cell's `Q` passes every row `p ⬝ N y ≤ D`; with
  `N = 2 I` (the pose `2 I`, which pushes `y` out of the polar) the rows fail.
- **A loop**: three such links from the facet `(1, 1, 0, 0)` to its antipode.
- **The crude bound** of a polynomial in a radius variable and a cube variable.
- **A real root** of the 24-cell's atlas with its certificate tree (compiled, `native_decide`):
  accepted, and refused with one segment witness moved to the other side of its mirror.
-/

namespace Nieuwland.HigherDimensions.Check.Examples

open Arith

/-! ## Halving a cell -/

/-- The cell `[0, 1] × [-1, 1]`. -/
def cell₀ : Cell := ⟨#[0, ⟨-1, 0⟩], #[1, 1]⟩

/-- Its centre in variable 0 is `1/2`, its half-width `1/2`. -/
example : cell₀.mid 0 = ⟨1, -1⟩ ∧ cell₀.half 0 = ⟨1, -1⟩ := by decide

/-- The lower half in variable 0 is `[0, 1/2] × [-1, 1]`, the upper `[1/2, 1] × [-1, 1]`. -/
example : (cell₀.lower 0).hi = #[⟨1, -1⟩, 1] ∧ (cell₀.upper 0).lo = #[⟨1, -1⟩, ⟨-1, 0⟩] := by
  decide

/-- A tree with one halving and two leaves. -/
example : (Tree.split 0 (.leaf .outside) (.leaf (.trace 0)) : Tree Charts.Zone).leaves = 2 := rfl

/-! ## A link and a loop with a constant pose -/

/-- Constant maps: the numerator `c I` and the denominator `1`. -/
def constMaps (c : Int) : Maps :=
  ⟨Array.ofFn (n := 16) fun e => if e.val / 4 = e.val % 4 then Poly.const ⟨c, 0⟩ else 0, 1, #[],
    #[]⟩

/-- No radius variables. -/
def noRad : Array Bool := #[false, false, false, false, false, false]

/-- The witness `½ q_a + ¼ q_b + ¼ q_c` (no corrections). -/
def wit : Witness := ⟨.fixed (.ofOdd 1 1 rfl, .ofOdd 1 2 rfl, .ofOdd 1 2 rfl), #[]⟩

/-- The facets `0 = (1, 1, 0, 0)` and `12 = (0, 1, 1, 0)` of `Q` share the triangle with the
vertices `2 = (0, 1, 0, 0)`, `8 = ½ (1, 1, 1, 1)` and `16 = ½ (1, 1, 1, -1)`. -/
example : cell24.Code.bodyTables.triangleOf 0 12 = some (2, 8, 16) := by decide

/-- The facets `0` and `3 = (-1, -1, 0, 0)` share nothing. -/
example : cell24.Code.bodyTables.triangleOf 0 3 = none := by decide

/-- **The identity pose passes the link**: `y = ½ q₂ + ¼ q₈ + ¼ q₁₆` has `p ⬝ y ≤ 1` for all 24
vertices `p` of `P`. -/
example : linkOK cell24.Code.bodyTables noRad cell₀ (constMaps 1) 0 12 wit = true := by
  decide +kernel

/-- **The pose `2 I` fails it**: `(1, 1, 0, 0) ⬝ 2 y = 2 > 1`. -/
example : linkOK cell24.Code.bodyTables noRad cell₀ (constMaps 2) 0 12 wit = false := by
  decide +kernel

/-- **A loop** `(1, 1, 0, 0) → (0, 1, 1, 0) → (-1, 0, 1, 0) → (-1, -1, 0, 0)` for the identity
pose. -/
example : loopOK cell24.Code.bodyTables noRad cell₀ (constMaps 1) #[0, 12, 6, 3]
    #[wit, wit, wit] = true := by decide +kernel

/-- A loop that does not end at the antipode is refused. -/
example : loopOK cell24.Code.bodyTables noRad cell₀ (constMaps 1) #[0, 12, 6]
    #[wit, wit] = false := by decide

/-! ## The crude bound -/

/-- `z₀ - z₀ z₁ - z₀²` with the radius variable `z₀ ∈ [1/2, 1]` and `z₁ ∈ [-1, 1]`: term by term
`1 · 1` (`z₀ ≤ 1`), `|-1| · 1` (odd in `z₁`), `-1 · (1/2)²` (a negative term at the lower end),
so `7/4`; the maximum is `1` (at `z₀ = 1`, `z₁ = -1`). -/
example : (Poly.mk #[2, 1] 0 #[0, 0, 1, -1, -1, 0]).crudeUpper #[true, false] #[⟨1, -1⟩, ⟨-1, 0⟩]
    #[1, 1] = ⟨7, -2⟩ := by decide +kernel

/-- Without the radius flag both variables are on `[-1, 1]`: `1 + 1 + 0` (`-z₀²` is at most
`0`). -/
example :
    (Poly.mk #[2, 1] 0 #[0, 0, 1, -1, -1, 0]).crudeUpper #[false, false] #[] #[] = ⟨2, 0⟩ := by
  decide +kernel

/-- `z₀ (z₀ - 1/2)` is divided by `z₀` (its low part vanishes): the quotient `z₀ - 1/2` and the
power `1`. -/
example : divideOutK #[true] (Poly.mk #[2] (-1) #[0, -1, 2]) =
    (Poly.mk #[1] (-1) #[-1, 2], #[1, 0, 0, 0, 0, 0]) := by
  decide +kernel

/-! ## A real root (compiled code, `native_decide`)

Root `88298` of the 24-cell's atlas (chart `ray 0 0 2`, patch `near`) with its certificate tree
from the solver (batch 42): seven leaves, six trace leaves and one loop of seven links. -/

/-- `n · 2^(-k)`. -/
abbrev dy (n k : Int) : Dyadic := Dyadic.ofIntWithPrec n k

/-- The certificate tree of root `88298`. -/
def tree88298 : Tree Charts.Zone :=
  (.split 5 (.split 4 (.leaf (.trace 25)) (.split 5 (.leaf (.trace 154)) (.leaf (.trace 154))))
    (.split 4 (.leaf (.trace 25)) (.split 5 (.split 4 (.leaf (.trace 154)) (.leaf (.trace 147)))
    (.leaf (.loop #[8, 0, 17, 23, 5, 9, 21, 11] #[⟨.fixed (dy (792620933) (30), 0, dy (281120891)
    (30)), #[(dy (-1443432615) (30), dy (1108466653) (29), dy (-773500691) (30))]⟩, ⟨.segment 2 0
    (-1) (dy (1) (0), dy (105263989) (30)), #[(dy (3602450839) (30), dy (-216244925) (27), dy
    (-1872491439) (30))]⟩, ⟨.fixed (dy (1) (0), 0, 0), #[(dy (-9393965997) (30), dy (259477947)
    (26), dy (5242318845) (30))]⟩, ⟨.fixed (0, 0, dy (1) (0)), #[(dy (1346496355) (30), dy
    (708246793) (27), dy (-7012470699) (30))]⟩, ⟨.segment 3 2 (-1) (dy (134113209) (27), dy (1)
    (0)), #[(dy (629220265) (30), dy (2518442523) (29), dy (-5666105311) (30))]⟩, ⟨.fixed (0, 0, dy
    (1) (0)), #[(dy (3598263943) (30), dy (4457908927) (30), dy (-4028086435) (29))]⟩, ⟨.fixed (0,
    0, dy (1) (0)), #[(dy (5795700863) (30), dy (577590097) (30), dy (-398330685) (26))]⟩])))))

/-- The check of root `88298` of the 24-cell's atlas with the tree `t`. -/
def check88298 (t : Tree Charts.Zone) : Bool :=
  match cell24.Proof.chartData.atlasRoot 88298 with
  | some (k, b) =>
    checkRoot cell24.Code.bodyTables cell24.Proof.chartData cell24.Code.normalTables k b t
  | none => false

/-- **Root `88298` is checked** (compiled code). -/
theorem check88298_native : check88298 tree88298 = true := by native_decide

/-- **A moved witness is refused** (compiled code): the loop's first segment witness with its sign
flipped, so on the other side of its mirror. -/
theorem check88298_flipped_native : check88298
    (.split 5 (.split 4 (.leaf (.trace 25)) (.split 5 (.leaf (.trace 154)) (.leaf (.trace 154))))
      (.split 4 (.leaf (.trace 25)) (.split 5 (.split 4 (.leaf (.trace 154)) (.leaf (.trace 147)))
      (.leaf (.loop #[8, 0, 17, 23, 5, 9, 21, 11] #[⟨.fixed (dy (792620933) (30), 0, dy (281120891)
      (30)), #[(dy (-1443432615) (30), dy (1108466653) (29), dy (-773500691) (30))]⟩, ⟨.segment 2 0
      (1) (dy (1) (0), dy (105263989) (30)), #[(dy (3602450839) (30), dy (-216244925) (27), dy
      (-1872491439) (30))]⟩, ⟨.fixed (dy (1) (0), 0, 0), #[(dy (-9393965997) (30), dy (259477947)
      (26), dy (5242318845) (30))]⟩, ⟨.fixed (0, 0, dy (1) (0)), #[(dy (1346496355) (30), dy
      (708246793) (27), dy (-7012470699) (30))]⟩, ⟨.segment 3 2 (-1) (dy (134113209) (27), dy (1)
      (0)), #[(dy (629220265) (30), dy (2518442523) (29), dy (-5666105311) (30))]⟩, ⟨.fixed (0, 0,
      dy (1) (0)), #[(dy (3598263943) (30), dy (4457908927) (30), dy (-4028086435) (29))]⟩, ⟨.fixed
      (0, 0, dy (1) (0)), #[(dy (5795700863) (30), dy (577590097) (30), dy (-398330685)
      (26))]⟩]))))) = false := by
  native_decide

end Nieuwland.HigherDimensions.Check.Examples
