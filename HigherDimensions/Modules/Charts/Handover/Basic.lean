import HigherDimensions.Modules.Charts.Facts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Zone hand-overs: the relation

`(k', z')` takes over `(k, z)` (`ChartData.HandsOver`) when `k'` is a chart of the atlas of lower
rank, `z'` lies in its domain, and both give the same improper map: the same `w`, and `m` up to a
positive factor. `w` depends only on the face, `s` and `v` (`ChartKind.w_congr`).
-/

namespace Nieuwland.HigherDimensions.Charts

namespace ChartData

variable (D : ChartData)

/-- `(k', z')` takes over `(k, z)`: a chart of the atlas of lower rank, a point of its domain, the
same `w` and the same `m` up to a positive factor. -/
def HandsOver (k : ChartKind) (z : ChartPoint) (k' : ChartKind) (z' : ChartPoint) : Prop :=
  k'.rank < k.rank ∧ D.InAtlas k' ∧ D.InDomain k' z' ∧
    (∃ t : ℝ, 0 < t ∧ D.m k z = t • D.m k' z') ∧ k'.w z' = k.w z

end ChartData

/-- `w` depends only on the face, `s` and `v`. -/
theorem ChartKind.w_congr {k k' : ChartKind} {z z' : ChartPoint} (hf : k'.face = k.face)
    (hs : k'.s z' = k.s z) (hv₁ : k'.v z' 0 = k.v z 0) (hv₂ : k'.v z' 1 = k.v z 1) :
    k'.w z' = k.w z := by
  simp only [ChartKind.w, hf, hs, hv₁, hv₂]

/-- In every chart, `w ≠ 0` iff `s ≠ 0`, and `s` is a product of radius variables: in particular
the first variable is positive where `w ≠ 0` in the near, far, corner and blow-up patches. -/
theorem ChartKind.s_ne_zero_of_w_ne_zero {k : ChartKind} {z : ChartPoint} (hw : k.w z ≠ 0) :
    k.s z ≠ 0 :=
  (k.w_ne_zero_iff z).mp hw

end Nieuwland.HigherDimensions.Charts
