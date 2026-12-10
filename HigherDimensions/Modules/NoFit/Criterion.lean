import HigherDimensions.Modules.NoFit.Screens
import HigherDimensions.Modules.NoFit.CentralSymmetry
import HigherDimensions.Modules.NoFit.AntipodalPaths
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The view-free criterion: antipodal chains and reflections do not fit

For a centrally symmetric polytope `P` in `ℝⁿ⁺¹` and an orthogonal `Φ` (notes/cell24.md, section 4):

- the translation of a fit can be dropped (`Modules/NoFit/CentralSymmetry.lean`), and then
  `h(z) < h(Φ z)` for every `z ≠ 0` with `Φ z` on the screen (`Modules/NoFit/Screens.lean`);
- so a view is excluded by a point of the **blocking set** `A_Φ = {z ≠ 0 | h(Φ z) ≤ h(z)}` with
  `Φ z` on its screen (`Polytope.not_shadow_subset_interior_of_mem_blockingSet`);
- **overlap lemma (V1)**: a polygonal path from `y₀` to `-y₀` in `A_Φ` meets every screen
  (`Modules/NoFit/AntipodalPaths.lean`), so it excludes every view and translation
  (`Polytope.not_fitsWith_of_antipodalPath`);
- **loops (V5)**: a segment between two points `a, b` of a facet `{p ⬝ᵥ x = 1}` of the polar with
  `Φ a`, `Φ b` in the polar lies in `A_Φ` (`Polytope.segment_subset_blockingSet`), so an antipodal
  chain excludes every fit (`Polytope.not_fitsWith_of_hasAntipodalChain`);
- **reflections**: if `Φᵀ` fixes a hyperplane `m^⊥` pointwise, every screen meets `m^⊥` outside `0`
  (`n ≥ 2`), where `h(Φᵀ z) = h(z)`: no fit (`Polytope.not_fitsWith_of_transpose_fixes`,
  `Polytope.not_fitsWith_of_isReflection`).
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {n : ℕ}

/-- In `ℝⁿ⁺¹` with `n ≥ 2`, any two hyperplanes through `0` meet outside `0`. -/
theorem exists_ne_zero_dotProduct_eq_zero (hn : 2 ≤ n) (a b : Fin (n + 1) → ℝ) :
    ∃ z ≠ 0, a ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = 0 := by
  let F : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (Matrix.of ![a, b]).mulVecLin
  have hker : LinearMap.ker F ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp only [Module.finrank_fin_fun]; omega)
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hFz : F z = 0 := hz
  refine ⟨z, hz0, ?_, ?_⟩
  · simpa [F] using congrFun hFz 0
  · simpa [F] using congrFun hFz 1

namespace Polytope

variable {P : Polytope (n + 1)}

/-- The **blocking set** `A_Φ` of `P` (notes/cell24.md, V1): the points `z ≠ 0` at which `Φ` does
not enlarge the support function, `h(Φ z) ≤ h(z)`. -/
def blockingSet (P : Polytope (n + 1)) (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {z | z ≠ 0 ∧ P.supportFun (Φ *ᵥ z) ≤ P.supportFun z}

/-- **A blocking point excludes the view.** If `z ∈ A_Φ` and `Φ z` is on the screen of `R`, the
shadow of `Φ P` does not lie in the interior of the shadow of `P` (without translation). -/
theorem not_shadow_subset_interior_of_mem_blockingSet (hne : P.vertices.Nonempty)
    {Φ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hΦ : Φ ∈ orthogonalGroup (Fin (n + 1)) ℝ)
    (hR : R ∈ orthogonalGroup (Fin (n + 1)) ℝ) {z : Fin (n + 1) → ℝ} (hz : z ∈ P.blockingSet Φ)
    (hzu : R (Fin.last n) ⬝ᵥ (Φ *ᵥ z) = 0) :
    ¬ {proj (R *ᵥ (Φ *ᵥ y)) | y ∈ P.hull} ⊆ interior {proj (R *ᵥ y) | y ∈ P.hull} := by
  intro h
  have hΦΦ : Φᵀ * Φ = 1 := (mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp hΦ
  have hback : Φᵀ *ᵥ (Φ *ᵥ z) = z := by rw [mulVec_mulVec, hΦΦ, one_mulVec]
  have hx : Φ *ᵥ z ≠ 0 := fun h0 => hz.1 (by rw [← hback, h0, mulVec_zero])
  have hlt := P.supportFun_lt_of_shadow_subset_interior hne hR h hx hzu
  rw [hback] at hlt
  exact not_le.mpr hlt hz.2

/-- **Overlap lemma (V1), polygonal form.** A polygonal path `y₀, …, y_k, -y₀` in the blocking set
`A_Φ` excludes every view and every translation.

Proof steps:
* The screen of `R`, pulled back by `Φ`: `z ↦ u ⬝ᵥ Φ z`. -/
theorem not_fitsWith_of_antipodalPath (hP : P.IsCentrallySymmetric) (hne : P.vertices.Nonempty)
    {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hΦ : Φ ∈ orthogonalGroup (Fin (n + 1)) ℝ)
    {k : ℕ} (y : Fin (k + 1) → Fin (n + 1) → ℝ)
    (hstep : ∀ i : Fin k, segment ℝ (y i.castSucc) (y i.succ) ⊆ P.blockingSet Φ)
    (hlast : segment ℝ (y (Fin.last k)) (-y 0) ⊆ P.blockingSet Φ) : ¬ P.FitsWith Φ := by
  rintro ⟨R, hR, t, hfit⟩
  have hR' := (mem_specialOrthogonalGroup_iff.mp hR).1
  have h0 := shadow_subset_interior_of_add hP hP (A := R * Φ) (B := R)
    (by simpa only [mulVec_mulVec] using hfit)
  simp only [← mulVec_mulVec] at h0
  let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => R (Fin.last n) ⬝ᵥ (Φ *ᵥ z)
      map_add' := fun a b => by rw [mulVec_add, dotProduct_add]
      map_smul' := fun c a => by rw [mulVec_smul, dotProduct_smul]; rfl }
  obtain ⟨z, hz, hfz⟩ := exists_mem_eq_zero_of_antipodalPath f y hstep hlast
  exact not_shadow_subset_interior_of_mem_blockingSet hne hΦ hR' hz hfz h0

/-- The polar of a centrally symmetric polytope is centrally symmetric. -/
theorem IsCentrallySymmetric.neg_mem_polar (hP : P.IsCentrallySymmetric) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ P.polar) : -x ∈ P.polar := fun p hp => by
  simpa [dotProduct_neg, neg_dotProduct] using hx (-p) (hP p hp)

/-- **A segment of a facet of the polar, mapped into the polar, blocks.** If `a` and `b` lie on the
facet `{p ⬝ᵥ x = 1}` (`p` a vertex) and `Φ a`, `Φ b` lie in the polar, then the segment `[a, b]`
lies in `A_Φ`: on it, `h(z) ≥ p ⬝ᵥ z = 1 ≥ h(Φ z)`. -/
theorem segment_subset_blockingSet (hne : P.vertices.Nonempty)
    {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {p a b : Fin (n + 1) → ℝ} (hp : p ∈ P.vertices)
    (ha : p ⬝ᵥ a = 1) (hb : p ⬝ᵥ b = 1) (hΦa : Φ *ᵥ a ∈ P.polar) (hΦb : Φ *ᵥ b ∈ P.polar) :
    segment ℝ a b ⊆ P.blockingSet Φ := by
  let S : Set (Fin (n + 1) → ℝ) := {z | p ⬝ᵥ z = 1} ∩ Φ.mulVecLin ⁻¹' P.polar
  have hS : Convex ℝ S :=
    (convex_hyperplane ⟨fun u v => dotProduct_add p u v, fun c u => dotProduct_smul c p u⟩ 1).inter
      (P.convex_polar.linear_preimage Φ.mulVecLin)
  refine (hS.segment_subset ⟨ha, hΦa⟩ ⟨hb, hΦb⟩).trans fun z ⟨hz1, hz2⟩ => ⟨?_, ?_⟩
  · rintro rfl
    simp at hz1
  · have hz1' : p ⬝ᵥ z = 1 := hz1
    exact ((P.mem_polar_iff hne).mp hz2).trans (hz1' ▸ P.le_supportFun hp z)

/-- **The loop criterion (V5).** An antipodal chain for an orthogonal `Φ` excludes every view and
every translation. -/
theorem not_fitsWith_of_hasAntipodalChain (hP : P.IsCentrallySymmetric)
    {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hΦ : Φ ∈ orthogonalGroup (Fin (n + 1)) ℝ)
    (h : P.HasAntipodalChain Φ) : ¬ P.FitsWith Φ := by
  obtain ⟨k, y, hy, hstep, ⟨p, hp, hpk, hp0⟩⟩ := h
  have hne : P.vertices.Nonempty := ⟨p, hp⟩
  refine not_fitsWith_of_antipodalPath hP hne hΦ y (fun i => ?_) ?_
  · obtain ⟨q, hq, h1, h2⟩ := hstep i
    exact segment_subset_blockingSet hne hq h1 h2 (hy _).2 (hy _).2
  · refine segment_subset_blockingSet hne hp hpk hp0 (hy _).2 ?_
    rw [mulVec_neg]
    exact hP.neg_mem_polar (hy 0).2

/-- **A map whose transpose fixes a hyperplane does not fit** (`n ≥ 2`). If `Φᵀ` fixes `m^⊥`
pointwise, every screen meets `m^⊥` in some `z ≠ 0`, where a fit would need
`h(z) = h(Φᵀ z) < h(z)`. -/
theorem not_fitsWith_of_transpose_fixes (hn : 2 ≤ n) (hP : P.IsCentrallySymmetric)
    (hne : P.vertices.Nonempty) {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (m : Fin (n + 1) → ℝ) (hfix : ∀ z, m ⬝ᵥ z = 0 → Φᵀ *ᵥ z = z) : ¬ P.FitsWith Φ := by
  rintro ⟨R, hR, t, hfit⟩
  have h0 := shadow_subset_interior_of_add hP hP (A := R * Φ) (B := R)
    (by simpa only [mulVec_mulVec] using hfit)
  simp only [← mulVec_mulVec] at h0
  obtain ⟨z, hz0, hzm, hzu⟩ := exists_ne_zero_dotProduct_eq_zero hn m (R (Fin.last n))
  have hlt := P.supportFun_lt_of_shadow_subset_interior hne
    (mem_specialOrthogonalGroup_iff.mp hR).1 h0 hz0 hzu
  rw [hfix z hzm] at hlt
  exact lt_irrefl _ hlt

/-- **A reflection does not fit** (`n ≥ 2`): it is symmetric and fixes its mirror `m^⊥`. -/
theorem not_fitsWith_of_isReflection (hn : 2 ≤ n) (hP : P.IsCentrallySymmetric)
    (hne : P.vertices.Nonempty) {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsReflection Φ) : ¬ P.FitsWith Φ := by
  obtain ⟨m, -, rfl⟩ := h
  refine not_fitsWith_of_transpose_fixes hn hP hne m fun z hz => ?_
  simp [transpose_sub, transpose_smul, transpose_vecMulVec, sub_mulVec, smul_mulVec,
    vecMulVec_mulVec, hz]

end Polytope

/-! ## Examples -/

/-- The blocking set of the identity: every `z ≠ 0`. -/
example (P : Polytope (n + 1)) {z : Fin (n + 1) → ℝ} : z ∈ P.blockingSet 1 ↔ z ≠ 0 := by
  simp [Polytope.blockingSet]

/-- **No centrally symmetric body in `ℝ³` fits through itself mirrored** in the plane `x₁ = 0`. -/
example (P : Polytope 3) (hP : P.IsCentrallySymmetric) (hne : P.vertices.Nonempty) :
    ¬ P.FitsWith (diagonal ![-1, 1, 1]) := by
  have h : IsReflection (diagonal ![(-1 : ℝ), 1, 1]) := by
    refine ⟨![1, 0, 0], fun h => by simpa using congrFun h 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [vecMulVec, dotProduct, Fin.sum_univ_three]
  exact Polytope.not_fitsWith_of_isReflection (n := 2) le_rfl hP hne h

open Classical in
/-- An antipodal chain of two points: for the square and its quarter turn `e₁ ↦ e₂ ↦ -e₁`, the
points `e₁, e₂` of the polar lie on the facet of `(1, 1)`, and `e₂, -e₁` on that of `(-1, 1)`; so
the quarter-turned square does not fit through the square. -/
example (sq : Polytope 2) (hsq : sq.vertices = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}) :
    sq.HasAntipodalChain !![0, -1; 1, 0] ∧ ¬ sq.FitsWith !![0, -1; 1, 0] := by
  have hpolar {x : Fin 2 → ℝ} (hx : |x 0| + |x 1| ≤ 1) : x ∈ sq.polar := by
    intro p hp
    simp only [hsq, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [dotProduct, Fin.sum_univ_two] <;>
      norm_num <;> linarith [le_abs_self (x 0), neg_abs_le (x 0), le_abs_self (x 1),
        neg_abs_le (x 1)]
  have hchain : sq.HasAntipodalChain !![0, -1; 1, 0] := by
    refine ⟨1, ![![1, 0], ![0, 1]], fun i => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> exact ⟨hpolar (by norm_num), hpolar (by simp [mulVec, dotProduct])⟩
    · fin_cases i
      exact ⟨![1, 1], by simp [hsq], by simp [dotProduct], by simp [dotProduct]⟩
    · exact ⟨![-1, 1], by simp [hsq], by simp [dotProduct], by simp [dotProduct]⟩
  have hsym : sq.IsCentrallySymmetric := by
    intro v hv
    simp only [hsq, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  refine ⟨hchain, Polytope.not_fitsWith_of_hasAntipodalChain (n := 1) hsym ?_ hchain⟩
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, one_apply]

end Nieuwland.HigherDimensions
