import HigherDimensions.Polytopes.cell24.Proof.Pose.NormalForm
import HigherDimensions.Modules.Pose.Examples

/-!
# Example: the 24-cell's normal form of one improper map

`Pose.Examples.Φ` (a quarter turn of `(e₀, e₁)`, then the reflection in `e₃^⊥`) is
`phi e₃ (1, 0, 0)` (`Modules/Pose/Examples.lean`), but `e₃` is not in the `chamber`. The symmetry
`h` that swaps `e₀` and `e₃` moves it to `e₀`, the chamber's ray `n`, with `m 0 = 1`:
`h Φ hᵀ = phi e₀ (0, 1, 0)` (`h_mul_Φ_mul_h`). `exists_normalForm` gives such a form for every
improper map, trace-maximal too. Not imported by any proof.
-/

open Matrix

namespace Nieuwland.HigherDimensions.cell24.Proof.Examples

open Pose.Examples (Φ m)

/-- The swap of `e₀` and `e₃` (its own transpose). -/
def h : M4 := !![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0]

/-- `h` as a row of `2 h` that the symmetry table check accepts. -/
theorem h_eq : h = Check.rowMatrix 1 #[0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [h, Check.rowMatrix, Check.ent]

theorem isSymmetry_h : IsSymmetry h := by
  rw [h_eq]
  exact Check.BodyTables.isSymmetry_rowMatrix bodyTables_listsVertices (by decide +kernel)

/-- `e₃` is not in the chamber; `h e₃ = e₀` is. -/
example : m ∉ chamber := fun hm => by
  have := hm 0
  norm_num [lam, m] at this

example : h *ᵥ m = ![1, 0, 0, 0] ∧ (![1, 0, 0, 0] : V4) ∈ chamber := by
  refine ⟨?_, fun k => ?_⟩
  · ext i
    fin_cases i <;> simp [h, m, mulVec, dotProduct, Fin.sum_univ_four]
  · fin_cases k <;> norm_num [lam]

/-- The normal form of `Φ`: `h Φ hᵀ = phi e₀ (0, 1, 0)`. -/
theorem h_mul_Φ_mul_h : h * Φ * hᵀ = phi ![1, 0, 0, 0] ![0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [h, Φ, mul_apply, Fin.sum_univ_four, phi, Pose.phiMap, Pose.toQuat, Pose.ofQuat,
      Pose.pureQuat, Quaternion.normSq_def', Pi.single_apply]

/-- The theorem, applied to `Φ`. -/
example : ∃ g g' : M4, IsSymmetry g ∧ IsSymmetry g' ∧ ∃ (m : V4) (w : Fin 3 → ℝ),
    g * Φ * g' = phi m w ∧ m 0 = 1 ∧ m ∈ chamber ∧ (∀ i, |w i| ≤ 1) ∧
      IsTraceMaximal (phi m w) :=
  exists_normalForm Pose.Examples.mem_orthogonalGroup Pose.Examples.det_Φ

end Nieuwland.HigherDimensions.cell24.Proof.Examples
