import HigherDimensions.Definitions.Rupertness
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orthogonal matrices and rotations

- `mem_orthogonalGroup_iff_dotProduct`: a square matrix is orthogonal exactly when its rows are
  orthonormal;
- `det_eq_one_or_eq_neg_one`: an orthogonal matrix has determinant `±1`;
- `exists_mem_SO_row_eq`: negating one row if needed turns an orthogonal matrix into a rotation, and
  keeps every other row.
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix is orthogonal exactly when its rows are orthonormal. -/
theorem mem_orthogonalGroup_iff_dotProduct {R : Matrix ι ι ℝ} :
    R ∈ orthogonalGroup ι ℝ ↔ ∀ i j, R i ⬝ᵥ R j = if i = j then 1 else 0 := by
  rw [mem_orthogonalGroup_iff, ← Matrix.ext_iff]
  simp only [mul_apply', one_apply]
  rfl

/-- An orthogonal matrix has determinant `±1`: `det R ^ 2 = det (R Rᵀ) = 1`. -/
theorem det_eq_one_or_eq_neg_one {R : Matrix ι ι ℝ} (hR : R ∈ orthogonalGroup ι ℝ) :
    R.det = 1 ∨ R.det = -1 := by
  have h := congr_arg det ((mem_orthogonalGroup_iff ι ℝ).mp hR)
  rw [det_mul, det_transpose, det_one] at h
  exact mul_self_eq_one_iff.mp h

/-- **An orthogonal matrix is a rotation after negating row `i₀` if needed.** The rotation keeps
every other row: `diag (1, …, -1, …, 1) R`, with `-1` at `i₀`, is orthogonal with determinant
`-det R`. -/
theorem exists_mem_SO_row_eq {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ orthogonalGroup (Fin d) ℝ) (i₀ : Fin d) : ∃ R' ∈ SO(d), ∀ i ≠ i₀, R' i = R i := by
  rcases det_eq_one_or_eq_neg_one hR with h | h
  · exact ⟨R, mem_specialOrthogonalGroup_iff.mpr ⟨hR, h⟩, fun _ _ => rfl⟩
  -- the reflection `D = diag (1, …, -1, …, 1)`
  let D : Matrix (Fin d) (Fin d) ℝ := diagonal (Function.update 1 i₀ (-1))
  have hD : D ∈ orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = i₀ <;> simp [hi]
  refine ⟨D * R, mem_specialOrthogonalGroup_iff.mpr ⟨mul_mem hD hR, ?_⟩, fun i hi => ?_⟩
  · rw [det_mul, h, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₀)]
    simp
  · funext j
    simp [D, diagonal_mul, Function.update_of_ne hi]

end Nieuwland.HigherDimensions
