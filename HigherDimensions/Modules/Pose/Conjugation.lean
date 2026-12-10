import HigherDimensions.Modules.Pose.Quaternion
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination

/-!
# Rotations of the quaternions

Real `4 × 4` matrices act on the quaternions `ℍ = ℝ⁴`, in the coordinates of the basis `1, i, j, k`
(`toQuat`, `ofQuat`).

- `toQuat_rmulMatrix_mulVec`, `toQuat_conjMatrix_mulVec`: the matrices of `y ↦ y a` and `y ↦ ȳ`;
- `rmulMatrix_mul_transpose`, `det_rmulMatrix`, `det_conjMatrix`: `y ↦ y a` is `|a|` times a
  rotation, `y ↦ ȳ` is improper;
- `toQuat_mulVec_mul_axis`: **a rotation `c` of `ℍ` that fixes `1` is a conjugation**,
  `c(y) q = q y` for its axis quaternion `q = (tr c, c₃₂ - c₂₃, c₁₃ - c₃₁, c₂₁ - c₁₂)`.

The last is the quaternion form of the Cayley parametrisation of `SO(3)`: when `tr c ≠ 0` the
rotation is `y ↦ q y q⁻¹`, and `q / tr c = 1 + w` with `w` the Cayley vector of `c` on `Im ℍ`. The
proof is an identity of degree two in the entries of `c`, modulo `cᵀ c = 1` and the cofactor
relations of `det c = 1`.
-/

open Matrix

namespace Nieuwland.HigherDimensions.Pose

@[simp] theorem toQuat_re (x : Fin 4 → ℝ) : (toQuat x).re = x 0 := rfl
@[simp] theorem toQuat_imI (x : Fin 4 → ℝ) : (toQuat x).imI = x 1 := rfl
@[simp] theorem toQuat_imJ (x : Fin 4 → ℝ) : (toQuat x).imJ = x 2 := rfl
@[simp] theorem toQuat_imK (x : Fin 4 → ℝ) : (toQuat x).imK = x 3 := rfl

@[simp] theorem toQuat_ofQuat (q : Quaternion ℝ) : toQuat (ofQuat q) = q := rfl

@[simp] theorem ofQuat_toQuat (x : Fin 4 → ℝ) : ofQuat (toQuat x) = x := by
  ext i; fin_cases i <;> rfl

theorem toQuat_injective : Function.Injective toQuat := fun x y h => by
  rw [← ofQuat_toQuat x, h, ofQuat_toQuat]

/-- The matrix of right multiplication `y ↦ y a`. -/
def rmulMatrix (a : Quaternion ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a.re, -a.imI, -a.imJ, -a.imK;
     a.imI, a.re, a.imK, -a.imJ;
     a.imJ, -a.imK, a.re, a.imI;
     a.imK, a.imJ, -a.imI, a.re]

/-- Example: right multiplication by `i` sends `1` to `i`. -/
example : rmulMatrix ⟨0, 1, 0, 0⟩ *ᵥ ![1, 0, 0, 0] = ![0, 1, 0, 0] := by
  ext i; fin_cases i <;> simp [rmulMatrix, mulVec, dotProduct, Fin.sum_univ_four]

/-- The matrix of conjugation `y ↦ ȳ`. -/
def conjMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

theorem toQuat_rmulMatrix_mulVec (a : Quaternion ℝ) (x : Fin 4 → ℝ) :
    toQuat (rmulMatrix a *ᵥ x) = toQuat x * a := by
  ext <;> simp [toQuat, rmulMatrix, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem toQuat_conjMatrix_mulVec (x : Fin 4 → ℝ) : toQuat (conjMatrix *ᵥ x) = star (toQuat x) := by
  ext <;> simp [toQuat, conjMatrix, mulVec, dotProduct, Fin.sum_univ_four]

theorem rmulMatrix_mul_transpose (a : Quaternion ℝ) :
    rmulMatrix a * (rmulMatrix a)ᵀ = Quaternion.normSq a • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [Quaternion.normSq_def']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rmulMatrix, mul_apply, Fin.sum_univ_four, one_apply] <;> ring

/-- Right multiplication by a unit quaternion is orthogonal. -/
theorem rmulMatrix_mem_orthogonalGroup {a : Quaternion ℝ} (ha : Quaternion.normSq a = 1) :
    rmulMatrix a ∈ orthogonalGroup (Fin 4) ℝ := by
  rw [mem_orthogonalGroup_iff, rmulMatrix_mul_transpose, ha, one_smul]

theorem det_rmulMatrix (a : Quaternion ℝ) : (rmulMatrix a).det = Quaternion.normSq a ^ 2 := by
  rw [Quaternion.normSq_def', det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, rmulMatrix, Fin.succAbove]
  ring

theorem det_conjMatrix : conjMatrix.det = -1 := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, conjMatrix, Fin.succAbove]

theorem conjMatrix_mem_orthogonalGroup : conjMatrix ∈ orthogonalGroup (Fin 4) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjMatrix, mul_apply, Fin.sum_univ_four, one_apply]

/-- The axis quaternion `(tr c, c₃₂ - c₂₃, c₁₃ - c₃₁, c₂₁ - c₁₂)` of a rotation `c` of `ℍ` that
fixes `1`: `c` is the conjugation by it (`toQuat_mulVec_mul_axis`). For the conjugation by a unit
`u`, it is `4 u.re • u`. -/
def axis (c : Matrix (Fin 4) (Fin 4) ℝ) : Quaternion ℝ :=
  ⟨c.trace, c 3 2 - c 2 3, c 1 3 - c 3 1, c 2 1 - c 1 2⟩

/-- Example: the quarter turn of the `(j, k)` plane (`j ↦ k`, `k ↦ -j`) has axis `2 + 2 i`; it is
the conjugation `y ↦ q y q⁻¹` by `q = 1 + i`. -/
example : axis !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] = ⟨2, 2, 0, 0⟩ := by
  ext <;> simp [axis, trace, Fin.sum_univ_four] <;> norm_num

/-- **A rotation of `ℍ` that fixes `1` is a conjugation:** `c(y) q = q y` for the axis quaternion
`q` of `c`.

Proof steps:
* The first column is `e₀`
* The columns and rows are orthonormal
* So is the first row
* The relations of the `3 × 3` block: orthonormal columns and rows, determinant 1
* The cofactor relations `c = cof c` of the block (from `adj c * c = det c`)
* The identity, one coordinate at a time -/
theorem toQuat_mulVec_mul_axis {c : Matrix (Fin 4) (Fin 4) ℝ} (hc : c ∈ orthogonalGroup (Fin 4) ℝ)
    (hdet : c.det = 1) (h1 : c *ᵥ Pi.single 0 1 = Pi.single 0 1) (x : Fin 4 → ℝ) :
    toQuat (c *ᵥ x) * axis c = axis c * toQuat x := by
  have col : ∀ i, c i 0 = Pi.single (M := fun _ => ℝ) 0 1 i := fun i => by
    rw [← h1]; simp [mulVec, dotProduct, Pi.single_apply]
  have h00 : c 0 0 = 1 := by simpa using col 0
  have h10 : c 1 0 = 0 := by simpa using col 1
  have h20 : c 2 0 = 0 := by simpa using col 2
  have h30 : c 3 0 = 0 := by simpa using col 3
  have hT : cᵀ * c = 1 := (mem_orthogonalGroup_iff' _ _).mp hc
  have hT' : c * cᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hc
  have hcol : ∀ i j, c 0 i * c 0 j + c 1 i * c 1 j + c 2 i * c 2 j + c 3 i * c 3 j =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := fun i j => by
    rw [← hT]; simp [mul_apply, Fin.sum_univ_four]
  have hrow : ∀ i j, c i 0 * c j 0 + c i 1 * c j 1 + c i 2 * c j 2 + c i 3 * c j 3 =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := fun i j => by
    rw [← hT']; simp [mul_apply, Fin.sum_univ_four]
  have hr0 := hrow 0 0
  simp only [h00, one_apply_eq] at hr0
  have h01 : c 0 1 = 0 := by nlinarith [sq_nonneg (c 0 1), sq_nonneg (c 0 2), sq_nonneg (c 0 3)]
  have h02 : c 0 2 = 0 := by nlinarith [sq_nonneg (c 0 1), sq_nonneg (c 0 2), sq_nonneg (c 0 3)]
  have h03 : c 0 3 = 0 := by nlinarith [sq_nonneg (c 0 1), sq_nonneg (c 0 2), sq_nonneg (c 0 3)]
  have hcol11 : c 1 1 * c 1 1 + c 2 1 * c 2 1 + c 3 1 * c 3 1 = 1 := by
    have := hcol 1 1; simp [h01, one_apply] at this; linarith
  have hcol12 : c 1 1 * c 1 2 + c 2 1 * c 2 2 + c 3 1 * c 3 2 = 0 := by
    have := hcol 1 2; simp [h01, h02, one_apply] at this; linarith
  have hcol13 : c 1 1 * c 1 3 + c 2 1 * c 2 3 + c 3 1 * c 3 3 = 0 := by
    have := hcol 1 3; simp [h01, h03, one_apply] at this; linarith
  have hcol22 : c 1 2 * c 1 2 + c 2 2 * c 2 2 + c 3 2 * c 3 2 = 1 := by
    have := hcol 2 2; simp [h02, one_apply] at this; linarith
  have hcol23 : c 1 2 * c 1 3 + c 2 2 * c 2 3 + c 3 2 * c 3 3 = 0 := by
    have := hcol 2 3; simp [h02, h03, one_apply] at this; linarith
  have hcol33 : c 1 3 * c 1 3 + c 2 3 * c 2 3 + c 3 3 * c 3 3 = 1 := by
    have := hcol 3 3; simp [h03, one_apply] at this; linarith
  have hrow11 : c 1 1 * c 1 1 + c 1 2 * c 1 2 + c 1 3 * c 1 3 = 1 := by
    have := hrow 1 1; simp [h10, one_apply] at this; linarith
  have hrow12 : c 1 1 * c 2 1 + c 1 2 * c 2 2 + c 1 3 * c 2 3 = 0 := by
    have := hrow 1 2; simp [h10, h20, one_apply] at this; linarith
  have hrow13 : c 1 1 * c 3 1 + c 1 2 * c 3 2 + c 1 3 * c 3 3 = 0 := by
    have := hrow 1 3; simp [h10, h30, one_apply] at this; linarith
  have hrow22 : c 2 1 * c 2 1 + c 2 2 * c 2 2 + c 2 3 * c 2 3 = 1 := by
    have := hrow 2 2; simp [h20, one_apply] at this; linarith
  have hrow23 : c 2 1 * c 3 1 + c 2 2 * c 3 2 + c 2 3 * c 3 3 = 0 := by
    have := hrow 2 3; simp [h20, h30, one_apply] at this; linarith
  have hrow33 : c 3 1 * c 3 1 + c 3 2 * c 3 2 + c 3 3 * c 3 3 = 1 := by
    have := hrow 3 3; simp [h30, one_apply] at this; linarith
  have hdet3 : c 1 1 * (c 2 2 * c 3 3 - c 2 3 * c 3 2) - c 1 2 * (c 2 1 * c 3 3 - c 2 3 * c 3 1) +
      c 1 3 * (c 2 1 * c 3 2 - c 2 2 * c 3 1) = 1 := by
    rw [← hdet, det_succ_row_zero]
    simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, h00, h01, h02, h03]
    ring
  have hcof11 : c 1 1 = c 2 2 * c 3 3 - c 2 3 * c 3 2 := by
    linear_combination (-(c 1 1)) * hdet3 + (c 2 2*c 3 3 - c 2 3*c 3 2) * hrow11 +
      (-c 1 2*c 3 3 + c 1 3*c 3 2) * hrow12 + (c 1 2*c 2 3 - c 1 3*c 2 2) * hrow13
  have hcof12 : c 1 2 = -c 2 1 * c 3 3 + c 2 3 * c 3 1 := by
    linear_combination (-(c 1 2)) * hdet3 + (-c 2 1*c 3 3 + c 2 3*c 3 1) * hrow11 +
      (c 1 1*c 3 3 - c 1 3*c 3 1) * hrow12 + (-c 1 1*c 2 3 + c 1 3*c 2 1) * hrow13
  have hcof13 : c 1 3 = c 2 1 * c 3 2 - c 2 2 * c 3 1 := by
    linear_combination (-(c 1 3)) * hdet3 + (c 2 1*c 3 2 - c 2 2*c 3 1) * hrow11 +
      (-c 1 1*c 3 2 + c 1 2*c 3 1) * hrow12 + (c 1 1*c 2 2 - c 1 2*c 2 1) * hrow13
  have hcof21 : c 2 1 = -c 1 2 * c 3 3 + c 1 3 * c 3 2 := by
    linear_combination (-(c 2 1)) * hdet3 + (c 2 2*c 3 3 - c 2 3*c 3 2) * hrow12 +
      (-c 1 2*c 3 3 + c 1 3*c 3 2) * hrow22 + (c 1 2*c 2 3 - c 1 3*c 2 2) * hrow23
  have hcof22 : c 2 2 = c 1 1 * c 3 3 - c 1 3 * c 3 1 := by
    linear_combination (-(c 2 2)) * hdet3 + (-c 2 1*c 3 3 + c 2 3*c 3 1) * hrow12 +
      (c 1 1*c 3 3 - c 1 3*c 3 1) * hrow22 + (-c 1 1*c 2 3 + c 1 3*c 2 1) * hrow23
  have hcof23 : c 2 3 = -c 1 1 * c 3 2 + c 1 2 * c 3 1 := by
    linear_combination (-(c 2 3)) * hdet3 + (c 2 1*c 3 2 - c 2 2*c 3 1) * hrow12 +
      (-c 1 1*c 3 2 + c 1 2*c 3 1) * hrow22 + (c 1 1*c 2 2 - c 1 2*c 2 1) * hrow23
  have hcof31 : c 3 1 = c 1 2 * c 2 3 - c 1 3 * c 2 2 := by
    linear_combination (-(c 3 1)) * hdet3 + (c 2 2*c 3 3 - c 2 3*c 3 2) * hrow13 +
      (-c 1 2*c 3 3 + c 1 3*c 3 2) * hrow23 + (c 1 2*c 2 3 - c 1 3*c 2 2) * hrow33
  have hcof32 : c 3 2 = -c 1 1 * c 2 3 + c 1 3 * c 2 1 := by
    linear_combination (-(c 3 2)) * hdet3 + (-c 2 1*c 3 3 + c 2 3*c 3 1) * hrow13 +
      (c 1 1*c 3 3 - c 1 3*c 3 1) * hrow23 + (-c 1 1*c 2 3 + c 1 3*c 2 1) * hrow33
  have hcof33 : c 3 3 = c 1 1 * c 2 2 - c 1 2 * c 2 1 := by
    linear_combination (-(c 3 3)) * hdet3 + (c 2 1*c 3 2 - c 2 2*c 3 1) * hrow13 +
      (-c 1 1*c 3 2 + c 1 2*c 3 1) * hrow23 + (c 1 1*c 2 2 - c 1 2*c 2 1) * hrow33
  ext <;> simp [axis, mulVec, dotProduct, Fin.sum_univ_four, trace, h00, h01, h02, h03,
    h10, h20, h30]
  · linear_combination (-x 3) * hcof12 + (x 2) * hcof13 + (x 3) * hcof21 + (-x 1) * hcof23 +
      (-x 2) * hcof31 + (x 1) * hcof32
  · linear_combination (x 2) * hcof21 + (-x 1) * hcof22 + (x 3) * hcof31 + (-x 1) * hcof33 +
      (x 1) * hcol11 + (x 2) * hcol12 + (x 3) * hcol13
  · linear_combination (-x 2) * hcof11 + (x 1) * hcof12 + (x 3) * hcof32 + (-x 2) * hcof33 +
      (x 1) * hcol12 + (x 2) * hcol22 + (x 3) * hcol23
  · linear_combination (-x 3) * hcof11 + (x 1) * hcof13 + (-x 3) * hcof22 + (x 2) * hcof23 +
      (x 1) * hcol13 + (x 2) * hcol23 + (x 3) * hcol33

end Nieuwland.HigherDimensions.Pose
