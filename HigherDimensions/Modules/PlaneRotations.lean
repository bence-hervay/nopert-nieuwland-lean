import HigherDimensions.Modules.Rotations
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Plane rotations, reflections and unit vectors

- `planeRot x y c s`, for orthonormal `x`, `y` and `c² + s² = 1`, turns the plane of `x` and `y`
  by the angle with cosine `c` and sine `s` (`x ↦ c x + s y`, `y ↦ c y - s x`) and keeps every
  vector orthogonal to both. It is orthogonal (`planeRot_mem_orthogonalGroup`), and
  `planeRot_mulVec` says what it does to any vector.
- `exists_mem_orthogonalGroup_mulVec_eq`: an orthogonal matrix takes any vector to any other of the
  same length (a reflection in the hyperplane between them).
- Orthogonal matrices keep dot products (`dotProduct_mulVec_mulVec`), and the coordinates of a unit
  vector lie in `[-1, 1]` (`abs_le_one_of_dotProduct_self_eq_one`).
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The turn of the plane of orthonormal `x` and `y` by the angle with cosine `c` and sine `s`:
`1 + (c - 1) (x xᵀ + y yᵀ) + s (y xᵀ - x yᵀ)`. -/
def planeRot (x y : ι → ℝ) (c s : ℝ) : Matrix ι ι ℝ :=
  1 + (c - 1) • (vecMulVec x x + vecMulVec y y) + s • (vecMulVec y x - vecMulVec x y)

/-- What `planeRot x y c s` does to a vector `v`. -/
lemma planeRot_mulVec (x y : ι → ℝ) (c s : ℝ) (v : ι → ℝ) :
    planeRot x y c s *ᵥ v =
      v + ((c - 1) * (x ⬝ᵥ v) - s * (y ⬝ᵥ v)) • x + ((c - 1) * (y ⬝ᵥ v) + s * (x ⬝ᵥ v)) • y := by
  ext i
  simp only [planeRot, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

omit [Fintype ι] in
/-- Turning back: the transpose of a plane rotation turns the other way. -/
lemma planeRot_transpose (x y : ι → ℝ) (c s : ℝ) : (planeRot x y c s)ᵀ = planeRot x y c (-s) := by
  simp only [planeRot, transpose_add, transpose_one, transpose_smul, transpose_sub,
    transpose_vecMulVec, neg_smul, ← smul_neg, neg_sub]

/-- **A plane rotation is orthogonal**: for orthonormal `x`, `y` and `c² + s² = 1`. -/
theorem planeRot_mem_orthogonalGroup {x y : ι → ℝ} {c s : ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : x ⬝ᵥ y = 0) (hcs : c ^ 2 + s ^ 2 = 1) : planeRot x y c s ∈ orthogonalGroup ι ℝ := by
  have hyx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, hxy]
  rw [mem_orthogonalGroup_iff, planeRot_transpose, ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec, planeRot_mulVec, planeRot_mulVec, one_mulVec]
  simp only [dotProduct_add, dotProduct_smul, hx, hy, hxy, hyx, smul_eq_mul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((x ⬝ᵥ v) * x i + (y ⬝ᵥ v) * y i) * hcs

/-- **Any vector can be turned to any other of the same length** by an orthogonal matrix: the
reflection `1 - 2 v vᵀ / (v · v)` in the hyperplane orthogonal to `v = p - q` (or `1` if
`p = q`). -/
theorem exists_mem_orthogonalGroup_mulVec_eq {p q : ι → ℝ} (h : p ⬝ᵥ p = q ⬝ᵥ q) :
    ∃ Q ∈ orthogonalGroup ι ℝ, Q *ᵥ p = q := by
  by_cases hpq : p = q
  · exact ⟨1, one_mem _, by rw [one_mulVec, hpq]⟩
  set v := p - q with hv
  have hvv : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) fun h0 => ?_
    exact sub_ne_zero.mpr hpq (dotProduct_self_eq_zero.mp h0.symm)
  set k := 2 / (v ⬝ᵥ v)
  have hk : k * (v ⬝ᵥ v) = 2 := div_mul_cancel₀ _ hvv.ne'
  set Q : Matrix ι ι ℝ := 1 - k • vecMulVec v v
  have hQ : ∀ w, Q *ᵥ w = w - (k * (v ⬝ᵥ w)) • v := by
    intro w
    ext i
    simp only [Q, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have hQt : Qᵀ = Q := by simp only [Q, transpose_sub, transpose_one, transpose_smul,
    transpose_vecMulVec]
  refine ⟨Q, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, hQt, ext_iff_mulVec]
    intro w
    rw [← mulVec_mulVec, hQ, hQ, one_mulVec]
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination k * (v ⬝ᵥ w) * v i * hk
  · -- `k (v · p) = 1`, since `v · v = p · p - 2 p · q + q · q = 2 (v · p)`
    have hvp : k * (v ⬝ᵥ p) = 1 := by
      have : v ⬝ᵥ v = 2 * (v ⬝ᵥ p) := by
        simp only [hv, sub_dotProduct, dotProduct_sub, dotProduct_comm q p]
        linear_combination -h
      rw [this] at hk
      linear_combination hk / 2
    rw [hQ, hvp, one_smul, hv, sub_sub_cancel]

/-- Orthogonal matrices keep dot products. -/
lemma dotProduct_mulVec_mulVec {U : Matrix ι ι ℝ} (hU : U ∈ orthogonalGroup ι ℝ) (v w : ι → ℝ) :
    (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hU,
    one_mulVec, dotProduct_comm]

omit [DecidableEq ι] in
/-- The coordinates of a unit vector lie in `[-1, 1]`. -/
lemma abs_le_one_of_dotProduct_self_eq_one {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) (i : ι) : |v i| ≤ 1 := by
  rw [abs_le_one_iff_mul_self_le_one, ← hv]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

end Nieuwland.HigherDimensions
