import HigherDimensions.Definitions
import HigherDimensions.Polytopes.Hypercube.Definition
import HigherDimensions.Polytopes.CrossPolytope.Definition
import HigherDimensions.Polytopes.Simplex.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Sanity checks of the definitions

Small facts that pin the definitions to their descriptions: in `ℝ³` the projection forgets `z`
(lean-new's `projXY`), the vertices of the hypercube and the cross-polytope are the described
points, and the simplex's extra point is `√2` from each unit vector.
-/

open Matrix

namespace Nieuwland.HigherDimensions

/-- In `ℝ³`, `proj` is lean-new's `projXY`: `(x, y, z) ↦ (x, y)`. -/
example (p : Fin 3 → ℝ) : proj p = ![p 0, p 1] := by
  funext i
  fin_cases i <;> rfl

/-- In `ℝ⁴`, `proj` forgets the fourth coordinate. -/
example (p : Fin 4 → ℝ) : proj p = ![p 0, p 1, p 2] := by
  funext i
  fin_cases i <;> rfl

/-- The hypercube's points are those with every coordinate `-1` or `1`. -/
example (d : ℕ) (x : Fin d → ℝ) :
    x ∈ (Hypercube.polytope d).vertices ↔ ∀ i, x i = -1 ∨ x i = 1 := by
  simp [Hypercube.polytope, Fintype.mem_piFinset]

/-- The cross-polytope's points are the `eᵢ` and the `-eᵢ`. -/
example (d : ℕ) (x : Fin d → ℝ) :
    x ∈ (CrossPolytope.polytope d).vertices ↔ ∃ i, x = Pi.single i 1 ∨ x = Pi.single i (-1) := by
  simp [CrossPolytope.polytope]

/-- The simplex's points are the `eᵢ` and `c (1, …, 1)`. -/
example (d : ℕ) (x : Fin d → ℝ) :
    x ∈ (Simplex.polytope d).vertices ↔
      x = (fun _ => (1 - √(d + 1)) / d) ∨ ∃ i, Pi.single i 1 = x := by
  simp [Simplex.polytope]

/-- The simplex's extra point `c (1, …, 1)`: `d c² - 2c - 1 = 0`, so
`|eᵢ - c (1, …, 1)|² = (1 - c)² + (d - 1) c² = 2 = |eᵢ - eⱼ|²` (`i ≠ j`). -/
example (d : ℕ) (hd : 1 ≤ d) :
    let c : ℝ := (1 - √(d + 1)) / d
    (1 - c) ^ 2 + (d - 1) * c ^ 2 = 2 := by
  intro c
  have hs : √((d : ℝ) + 1) ^ 2 = d + 1 := Real.sq_sqrt (by positivity)
  have h0 : (d : ℝ) ≠ 0 := by positivity
  simp only [c]
  field_simp
  linear_combination (d : ℝ) * hs

/-- Nopert is not Rupert. -/
example (d : ℕ) (P : Polytope d) : P.IsNopert ↔ ¬ P.IsRupert := Iff.rfl

end Nieuwland.HigherDimensions
