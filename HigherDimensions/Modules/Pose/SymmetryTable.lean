import HigherDimensions.Modules.Pose.Code.SymmetryTable
import HigherDimensions.Modules.Pose.Symmetries
import HigherDimensions.Modules.Check.Chain

/-!
# The meaning of a body's symmetry table

A table row `g` (16 integers, row-major) stands for the real matrix `2 ^ (-e) g` (`rowMatrix e g`).
If the row passes `symOkRow` and the table of `P` lists `P`'s vertices, that matrix is a symmetry
of `P` (`isSymmetry_rowMatrix`); its determinant is `det4 g / 2 ^ (4 e)` (`det_rowMatrix`). For a
body's table: `BodyTables.symR s`, `isSymmetry_symR`, `det_symR`, and `symOk_of_allSymsOk` (one
pass over the table checks every row).
-/

open Matrix

namespace Nieuwland.HigherDimensions.Check

/-- A table row as a real matrix: entry `(i, j)` is `g[4 i + j] / 2 ^ e`. -/
noncomputable def rowMatrix (e : ℕ) (g : Array Int) : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun i j => (ent g i j : ℝ) / 2 ^ e

theorem val_fin4 : ((0 : Fin 4) : ℕ) = 0 ∧ ((1 : Fin 4) : ℕ) = 1 ∧ ((2 : Fin 4) : ℕ) = 2 ∧
    ((3 : Fin 4) : ℕ) = 3 := ⟨rfl, rfl, rfl, rfl⟩

theorem rowMatrix_mem_orthogonalGroup {e : ℕ} {g : Array Int} (h : isOrthogonalRow e g = true) :
    rowMatrix e g ∈ orthogonalGroup (Fin 4) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  have h' : rowDot g i j = if (i : ℕ) = j then 4 ^ e else 0 := by
    simp only [isOrthogonalRow, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h i i.2 j j.2
  have hc : ((rowDot g i j : ℤ) : ℝ) = (ent g i 0 : ℝ) * ent g j 0 + (ent g i 1 : ℝ) * ent g j 1 +
      (ent g i 2 : ℝ) * ent g j 2 + (ent g i 3 : ℝ) * ent g j 3 := by
    simp [rowDot]
  have h4 : (4 : ℝ) ^ e = (2 ^ e) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : (2 : ℝ) ^ e ≠ 0 := by positivity
  simp only [mul_apply, transpose_apply, rowMatrix, of_apply, Fin.sum_univ_four, one_apply,
    val_fin4]
  rw [h'] at hc
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, Int.cast_pow, Int.cast_ofNat] at hc ⊢
    field_simp
    linear_combination -hc + h4
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp only [hij', hij, ite_false, Int.cast_zero] at hc ⊢
    field_simp
    linear_combination -hc

namespace BodyTables

variable (B : BodyTables)

/-- Symmetry `s` of the table as a real matrix, `2 ^ (-symExp)` times its row. -/
noncomputable def symR (s : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  rowMatrix B.symExp (B.syms.getD s #[])

variable {B}

/-- A row that sends vertex `k` of the table to `2 ^ symExp` times vertex `k'`. -/
theorem rowMatrix_mulVec_pR {g : Array Int} {k k' : ℕ}
    (h : ∀ i < 4, B.applyRow g k i = 2 ^ B.symExp * B.pv k' i) :
    rowMatrix B.symExp g *ᵥ B.pR k = B.pR k' := by
  funext i
  have hc := congrArg (fun z : ℤ => (z : ℝ)) (h i i.2)
  simp only [applyRow] at hc
  push_cast at hc
  simp only [mulVec, dotProduct, Fin.sum_univ_four, rowMatrix, of_apply, pR, val_fin4]
  field_simp
  linear_combination hc

/-- **A row that passes the checks is a symmetry of `P`.** -/
theorem isSymmetry_rowMatrix {P : Polytope 4} (hB : B.ListsVertices P) {g : Array Int}
    (h : B.symOkRow g = true) : P.IsSymmetry (rowMatrix B.symExp g) := by
  simp only [symOkRow, Bool.and_eq_true] at h
  refine ⟨rowMatrix_mem_orthogonalGroup h.1, fun v hv => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (hB v).mp hv
  have h2 := h.2
  simp only [mapsVerticesRow, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h2
  obtain ⟨k', hk', hi⟩ := h2 k hk
  rw [rowMatrix_mulVec_pR hi]
  exact (hB _).mpr ⟨k', hk', rfl⟩

theorem isSymmetry_symR {P : Polytope 4} (hB : B.ListsVertices P) {s : ℕ} (h : B.symOk s = true) :
    P.IsSymmetry (B.symR s) :=
  isSymmetry_rowMatrix hB h

/-- One pass over the table checks every row. -/
theorem symOk_of_allSymsOk (h : B.allSymsOk = true) {s : ℕ} (hs : s < B.syms.size) :
    B.symOk s = true := by
  simp only [allSymsOk, List.all_eq_true] at h
  have := h _ (Array.getElem_mem_toList hs)
  simpa [symOk, Array.getD, hs] using this

end BodyTables

/-- The determinant of a row's matrix. -/
theorem det_rowMatrix (e : ℕ) (g : Array Int) :
    (rowMatrix e g).det = (det4 g : ℝ) / 2 ^ (4 * e) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, rowMatrix, det4, minor3, Fin.succAbove]
  field_simp
  ring

theorem BodyTables.det_symR (B : BodyTables) (s : ℕ) :
    (B.symR s).det = (B.symDet s : ℝ) / 2 ^ (4 * B.symExp) :=
  det_rowMatrix _ _

end Nieuwland.HigherDimensions.Check
