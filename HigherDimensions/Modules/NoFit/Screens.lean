import HigherDimensions.Modules.NoFit.SupportFunctions
import HigherDimensions.Modules.Shadows
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.NormNum

/-!
# Strict shadow inclusion and support functions

A rotation `R` of `ℝⁿ⁺¹` shows space along its last row `u` (the **view**); the **screen** is
`u^⊥`, and `proj ∘ R` maps it isometrically onto `ℝⁿ`: for `b` on the screen,
`proj (R a) ⬝ᵥ proj (R b) = a ⬝ᵥ b` (`proj_mulVec_dotProduct_proj_mulVec`).

If the shadow of a point `y` is an interior point of the shadow of a set `H`, then `y` is
strictly below every bound of `H` in every direction `x ≠ 0` of the screen: the shadow of `y` can
move a little along the shadow of `x` and stay in the shadow of `H`
(`dotProduct_lt_of_proj_mem_interior`). So if the shadow of the plug `Φ P₁` lies in the interior
of the shadow of the hole `P₂`, then `h_{P₁}(Φᵀ x) < h_{P₂}(x)` for every `x ≠ 0` on the screen
(`Polytope.supportFun_lt_of_shadow_subset_interior`; notes/cell24.md, section 1).
-/

open Matrix Filter Topology

namespace Nieuwland.HigherDimensions

variable {n : ℕ}

/-- An orthogonal matrix keeps dot products. -/
theorem mulVec_dotProduct_mulVec {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ orthogonalGroup (Fin d) ℝ) (a b : Fin d → ℝ) : (R *ᵥ a) ⬝ᵥ (R *ᵥ b) = a ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR, one_mulVec]

/-- **The screen is seen isometrically.** For `R` orthogonal and `b` on the screen
(`R (last) ⬝ᵥ b = 0`), `proj (R a) ⬝ᵥ proj (R b) = a ⬝ᵥ b`. -/
theorem proj_mulVec_dotProduct_proj_mulVec {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R ∈ orthogonalGroup (Fin (n + 1)) ℝ) (a : Fin (n + 1) → ℝ) {b : Fin (n + 1) → ℝ}
    (hb : R (Fin.last n) ⬝ᵥ b = 0) : proj (R *ᵥ a) ⬝ᵥ proj (R *ᵥ b) = a ⬝ᵥ b := by
  rw [← mulVec_dotProduct_mulVec hR a b]
  change ∑ i : Fin n, (R *ᵥ a) i.castSucc * (R *ᵥ b) i.castSucc = ∑ i, (R *ᵥ a) i * (R *ᵥ b) i
  rw [Fin.sum_univ_castSucc]
  have hb' : (R *ᵥ b) (Fin.last n) = 0 := hb
  rw [hb', mul_zero, add_zero]

/-- **Interior shadow points are strictly inside in screen directions.** If the shadow of `y` is
an interior point of the shadow of `H`, and `x ≠ 0` is on the screen (`R (last) ⬝ᵥ x = 0`), then
`y ⬝ᵥ x < c` for every bound `c` of `⬝ᵥ x` on `H`.

Proof steps:
* Move the shadow of `y` a little along the shadow of `x`. -/
theorem dotProduct_lt_of_proj_mem_interior {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R ∈ orthogonalGroup (Fin (n + 1)) ℝ) {H : Set (Fin (n + 1) → ℝ)} {y : Fin (n + 1) → ℝ}
    (hy : proj (R *ᵥ y) ∈ interior {proj (R *ᵥ z) | z ∈ H}) {x : Fin (n + 1) → ℝ} (hx : x ≠ 0)
    (hxu : R (Fin.last n) ⬝ᵥ x = 0) {c : ℝ} (hc : ∀ z ∈ H, z ⬝ᵥ x ≤ c) : y ⬝ᵥ x < c := by
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  have hmove : Tendsto (fun ε : ℝ => proj (R *ᵥ y) + ε • proj (R *ᵥ x)) (𝓝[>] 0)
      (𝓝 (proj (R *ᵥ y))) := by
    have hc : Continuous fun ε : ℝ => proj (R *ᵥ y) + ε • proj (R *ᵥ x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨z, hz, hzε⟩, hε⟩ :=
    ((hmove.eventually (mem_interior_iff_mem_nhds.mp hy)).and self_mem_nhdsWithin).exists
  have key : z ⬝ᵥ x = y ⬝ᵥ x + ε * (x ⬝ᵥ x) := by
    rw [← proj_mulVec_dotProduct_proj_mulVec hR z hxu, hzε, add_dotProduct, smul_dotProduct,
      proj_mulVec_dotProduct_proj_mulVec hR y hxu, proj_mulVec_dotProduct_proj_mulVec hR x hxu,
      smul_eq_mul]
  have hε' : 0 < ε := hε
  nlinarith [hc z hz, mul_pos hε' hxx]

/-- **A fit makes the support function smaller on the screen** (notes/cell24.md, section 1). If the
shadow of the plug `Φ P₁` lies in the interior of the shadow of the hole `P₂`, then
`h_{P₁}(Φᵀ x) < h_{P₂}(x)` for every `x ≠ 0` on the screen. -/
theorem Polytope.supportFun_lt_of_shadow_subset_interior {plug hole : Polytope (n + 1)}
    (hne : plug.vertices.Nonempty) {Φ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R ∈ orthogonalGroup (Fin (n + 1)) ℝ)
    (h : {proj (R *ᵥ (Φ *ᵥ y)) | y ∈ plug.hull} ⊆ interior {proj (R *ᵥ y) | y ∈ hole.hull})
    {x : Fin (n + 1) → ℝ} (hx : x ≠ 0) (hxu : R (Fin.last n) ⬝ᵥ x = 0) :
    plug.supportFun (Φᵀ *ᵥ x) < hole.supportFun x := by
  obtain ⟨p, hp, hpx⟩ := plug.exists_mem_vertices_supportFun_eq hne (Φᵀ *ᵥ x)
  rw [← hpx, dotProduct_mulVec, vecMul_transpose]
  exact dotProduct_lt_of_proj_mem_interior hR (h ⟨p, subset_convexHull ℝ _ hp, rfl⟩) hx hxu
    fun z hz => hole.dotProduct_le_supportFun hz x

/-! ## Example -/

/-- The screen keeps the dot products with the vectors across the view: with `R = 1` (the view
along the last axis) and `b₃ = 0`, `proj a ⬝ᵥ proj b = a ⬝ᵥ b`. -/
example : proj (![1, 2, 3] : Fin 3 → ℝ) ⬝ᵥ proj ![4, 5, 0] = 14 := by
  have h := proj_mulVec_dotProduct_proj_mulVec (n := 2) (one_mem _) ![1, 2, 3]
    (b := ![4, 5, 0]) (by simp [one_apply, dotProduct, Fin.last])
  simp only [one_mulVec] at h
  rw [h]
  norm_num [dotProduct, Fin.sum_univ_succ]

end Nieuwland.HigherDimensions
