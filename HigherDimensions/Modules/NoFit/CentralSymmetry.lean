import HigherDimensions.Modules.Shadows
import HigherDimensions.Modules.NoFit.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Centrally symmetric polytopes: the translation can be dropped

A linear map sending vertices to vertices maps the hull into itself (`Polytope.mulVec_mem_hull`).
A polytope is centrally symmetric (about `0`) when `-v` is a vertex with every vertex `v`; then its
hull and all its shadows are centrally symmetric (`Polytope.IsCentrallySymmetric.neg_mem_hull`).

If a centrally symmetric shape `S`, moved by `t`, lies in the interior of a centrally symmetric
convex shape `T`, then so does `S` itself (`subset_interior_of_add_mem_interior`): for `s ∈ S` both
`s + t` and `s - t = -((-s) + t)` are interior points of `T`, and `s` is their midpoint. So a fit of
a centrally symmetric plug through a centrally symmetric hole needs no translation
(`Polytope.shadow_subset_interior_of_add`).
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {d : ℕ}

/-- `P` is **centrally symmetric** (about `0`): with every vertex `v`, `-v` is a vertex too. -/
def Polytope.IsCentrallySymmetric (P : Polytope d) : Prop :=
  ∀ v ∈ P.vertices, -v ∈ P.vertices

/-- The hull of a centrally symmetric polytope is centrally symmetric. -/
theorem Polytope.IsCentrallySymmetric.neg_mem_hull {P : Polytope d}
    (hP : P.IsCentrallySymmetric) {x : Fin d → ℝ} (hx : x ∈ P.hull) : -x ∈ P.hull := by
  have h := (-LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).image_convexHull
    (P.vertices : Set (Fin d → ℝ))
  have hx' : -x ∈ (-LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] _) '' P.hull := ⟨x, hx, rfl⟩
  rw [Polytope.hull, h] at hx'
  refine convexHull_mono ?_ hx'
  rintro _ ⟨v, hv, rfl⟩
  exact hP v hv

/-- A linear map that sends every vertex of `P` to a vertex of `P` maps the hull of `P` into
itself. -/
theorem Polytope.mulVec_mem_hull {P : Polytope d} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ v ∈ P.vertices, A *ᵥ v ∈ P.vertices) {x : Fin d → ℝ} (hx : x ∈ P.hull) :
    A *ᵥ x ∈ P.hull := by
  have hx' : A *ᵥ x ∈ A.mulVecLin '' P.hull := ⟨x, hx, rfl⟩
  rw [Polytope.hull, LinearMap.image_convexHull] at hx'
  refine convexHull_mono ?_ hx'
  rintro _ ⟨v, hv, rfl⟩
  exact hA v hv

/-- The shadows `{proj (A x) | x ∈ P}` of a centrally symmetric polytope are centrally
symmetric. -/
theorem Polytope.IsCentrallySymmetric.neg_mem_shadow {P : Polytope d}
    (hP : P.IsCentrallySymmetric) (A : Matrix (Fin d) (Fin d) ℝ) {y : Fin (d - 1) → ℝ}
    (hy : y ∈ {proj (A *ᵥ x) | x ∈ P.hull}) : -y ∈ {proj (A *ᵥ x) | x ∈ P.hull} := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨-x, hP.neg_mem_hull hx, by rw [mulVec_neg, proj_neg]⟩

/-- The shadows `{proj (A x) | x ∈ P}` of a polytope are convex: images of a convex set under a
linear map. -/
theorem Polytope.convex_shadow (P : Polytope d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Convex ℝ {proj (A *ᵥ x) | x ∈ P.hull} :=
  (convex_convexHull ℝ _).linear_image ((projₗ d).comp A.mulVecLin)

/-- The interior of a centrally symmetric set is centrally symmetric. -/
theorem neg_mem_interior {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousNeg E]
    {T : Set E} (hT : ∀ x ∈ T, -x ∈ T) {x : E} (hx : x ∈ interior T) :
    -x ∈ interior T := by
  refine interior_maximal (fun y hy => ?_) isOpen_interior.neg (Set.neg_mem_neg.mpr hx)
  simpa using hT _ (interior_subset hy)

section Translation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℝ E]

/-- **The translation can be dropped.** If `S` and `T` are centrally symmetric, `T` is convex, and
`S` moved by `t` lies in the interior of `T`, then `S` itself lies in the interior of `T`: `s` is
the midpoint of `s + t` and `s - t = -((-s) + t)`. -/
theorem subset_interior_of_add_mem_interior {S T : Set E} (hS : ∀ s ∈ S, -s ∈ S)
    (hT : ∀ x ∈ T, -x ∈ T) (hTc : Convex ℝ T) {t : E} (h : ∀ s ∈ S, s + t ∈ interior T) :
    S ⊆ interior T := by
  intro s hs
  have h₁ := h s hs
  have h₂ := neg_mem_interior hT (h (-s) (hS s hs))
  have hmid := hTc.interior h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  convert hmid using 1
  module

end Translation

/-- **A fit of centrally symmetric polytopes needs no translation.** If the shadow of the plug
under `A`, moved by `t`, lies in the interior of the shadow of the hole under `B`, so does the
unmoved shadow. -/
theorem Polytope.shadow_subset_interior_of_add {plug hole : Polytope d}
    (hplug : plug.IsCentrallySymmetric) (hhole : hole.IsCentrallySymmetric)
    {A B : Matrix (Fin d) (Fin d) ℝ} {t : Fin (d - 1) → ℝ}
    (h : {proj (A *ᵥ x) + t | x ∈ plug.hull} ⊆ interior {proj (B *ᵥ x) | x ∈ hole.hull}) :
    {proj (A *ᵥ x) | x ∈ plug.hull} ⊆ interior {proj (B *ᵥ x) | x ∈ hole.hull} :=
  subset_interior_of_add_mem_interior (fun _ hs => hplug.neg_mem_shadow A hs)
    (fun _ hx => hhole.neg_mem_shadow B hx) (hole.convex_shadow B)
    (fun _ ⟨x, hx, hs⟩ => h ⟨x, hx, by rw [hs]⟩)

/-! ## Example -/

open Classical in
/-- The square `[-1, 1]²` is centrally symmetric. -/
example (sq : Polytope 2) (hsq : sq.vertices = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}) :
    sq.IsCentrallySymmetric := by
  intro v hv
  simp only [hsq, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl <;> simp

end Nieuwland.HigherDimensions
