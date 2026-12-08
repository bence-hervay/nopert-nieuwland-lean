import HigherDimensions.Definitions.Rupertness
import HigherDimensions.Modules.Staircase
import HigherDimensions.Polytopes.Hypercube.Definition
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The hypercube is Rupert: the proof

The plug is the hypercube itself (`R₁ = 1`), the hole is turned by a rotation `R` under which every
axis looks short, and there is no move (`t = 0`). It is the cross-polytope's proof turned around
(`CrossPolytope.Proof`): the same rotations, with the same screen lengths.

The plug's shadow is the box `[-1, 1]ᵈ⁻¹`. A point `y` of the screen lies in the shadow of `R C`
(`C` the hypercube) when the point `Rᵀ (y, 0)` of `ℝᵈ`, which `R` turns to `(y, 0)`, lies in `C`.
So the hole's shadow contains the open convex set `U` of the `y` with `Rᵀ (y, 0)` in the open box
`(-1, 1)ᵈ`. A corner `y` of the plug's shadow, all `yᵢ = ±1`, has
`|(Rᵀ (y, 0))ₖ| = |∑ᵢ R i k yᵢ| ≤ screenLength R k` (`abs_transpose_mulVec_lift_le`), so it lies in
`U` as soon as every axis has screen length below `1` (`isRupert_of_screenLength_lt_one`), and the
staircase rotations do that in every dimension (`exists_mem_SO_screenLength_lt_one`).
-/

open Matrix

namespace Nieuwland.HigherDimensions.Hypercube.Proof

/-- The vertices of the hypercube are the points with all coordinates `±1`. -/
lemma mem_vertices {d : ℕ} {v : Fin d → ℝ} :
    v ∈ (polytope d).vertices ↔ ∀ i, v i = -1 ∨ v i = 1 := by
  simp [polytope, Fintype.mem_piFinset]

/-- **The hypercube is the box `[-1, 1]ᵈ`.** -/
lemma hull_eq (d : ℕ) : (polytope d).hull = Set.univ.pi fun _ => Set.Icc (-1) 1 := by
  rw [← convexHull_pi_neg_one_one, Polytope.hull, polytope, Fintype.coe_piFinset]
  simp

/-- The coordinates of `Rᵀ (y, 0)` for `y` in the box `[-1, 1]ⁿ` are bounded by the screen
lengths: `|(Rᵀ (y, 0))ₖ| = |∑ᵢ R i k yᵢ| ≤ ∑ᵢ |R i k| = screenLength R k`. -/
lemma abs_transpose_mulVec_lift_le {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1) (k : Fin (n + 1)) :
    |(Rᵀ *ᵥ lift n y) k| ≤ screenLength R k := by
  rw [screenLength_succ]
  simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_castSucc, lift_castSucc, lift_last,
    mul_zero, add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hy i)

/-- **The key fact for the hypercube**: it is Rupert if some rotation `R` gives every axis a
screen length below `1`. The plug stays, the hole is turned by `R`, and there is no move; the
points `y` of the screen with `Rᵀ (y, 0)` in the open box separate the two shadows. -/
theorem isRupert_of_screenLength_lt_one {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R ∈ SO(n + 1)) (hL : ∀ k, screenLength R k < 1) : (polytope (n + 1)).IsRupert := by
  -- `y ↦ Rᵀ (y, 0)`, and the open box `(-1, 1)ⁿ⁺¹`
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := Rᵀ.mulVecLin ∘ₗ lift n
  let B : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ => Set.Ioo (-1) 1
  refine Polytope.fitsThrough_of_isOpen_of_convex (one_mem _) hR 0 (U := f ⁻¹' B)
    ((isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage
      (LinearMap.continuous_of_finiteDimensional f))
    ((convex_pi fun _ _ => convex_Ioo (-1) 1).linear_preimage f) (fun v hv => ?_)
    (fun y (hy : f y ∈ B) => ?_)
  · -- the plug's vertices: corners of the box, inside `U`
    have hv' : ∀ i : Fin n, |proj v i| ≤ 1 := fun i => by
      rcases mem_vertices.mp hv i.castSucc with h | h <;> simp [proj_apply_castSucc, h]
    change f (proj (1 *ᵥ v) + 0) ∈ B
    rw [one_mulVec, add_zero]
    exact fun k _ => abs_lt.mp ((abs_transpose_mulVec_lift_le R hv' k).trans_lt (hL k))
  · -- `U` lies in the hole's shadow: `Rᵀ (y, 0)` is in the hypercube, and `R` turns it to `(y, 0)`
    refine ⟨f y, ?_, ?_⟩
    · rw [hull_eq]
      exact fun k _ => Set.Ioo_subset_Icc_self (hy k trivial)
    · have hRRt : R * Rᵀ = 1 :=
        (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp hR).1
      change proj (R *ᵥ (Rᵀ *ᵥ lift n y)) = y
      rw [mulVec_mulVec, hRRt, one_mulVec, proj_lift]

/-- The `d`-dimensional hypercube is Rupert for every `d ≥ 2`. -/
theorem isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨R, hR, hL⟩ := exists_mem_SO_screenLength_lt_one n
  exact isRupert_of_screenLength_lt_one hR hL

end Nieuwland.HigherDimensions.Hypercube.Proof
