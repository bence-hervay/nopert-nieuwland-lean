import HigherDimensions.Modules.NoFit.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Symmetries of a polytope

`P.IsSymmetry g`: `g` is orthogonal and maps every vertex of `P` to a vertex of `P`. The facts that
follow from the definition alone:

- `IsSymmetry.one`, `IsSymmetry.mul`, `IsSymmetry.transpose`, `IsSymmetry.neg_one`: the symmetries
  form a group (`gᵀ = g⁻¹`), which contains `-1` when `P` is centrally symmetric;
- `IsSymmetry.exists_mulVec_eq`: a symmetry maps the vertices onto the vertices;
- `IsSymmetry.mulVec_mem_polar`: it maps the polar into itself;
- `finite_isSymmetry`: there are finitely many when the vertices span `ℝᵈ`;
- `HasAntipodalChain.of_mul_mul`: an antipodal chain for `g Φ g'`, with `g, g'` symmetries, gives
  one for `Φ` (the points `g' yᵢ`).
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {d : ℕ} {P : Polytope d} {g h : Matrix (Fin d) (Fin d) ℝ}

theorem transpose_mul_self_of_mem_orthogonalGroup (hg : g ∈ orthogonalGroup (Fin d) ℝ) :
    gᵀ * g = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp hg

theorem mul_transpose_self_of_mem_orthogonalGroup (hg : g ∈ orthogonalGroup (Fin d) ℝ) :
    g * gᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp hg

/-- An orthogonal map keeps dot products. -/
theorem dotProduct_mulVec_mulVec_of_mem_orthogonalGroup (hg : g ∈ orthogonalGroup (Fin d) ℝ)
    (x y : Fin d → ℝ) : (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    transpose_mul_self_of_mem_orthogonalGroup hg, one_mulVec]

namespace Polytope.IsSymmetry

theorem orthogonal (hg : P.IsSymmetry g) : g ∈ orthogonalGroup (Fin d) ℝ := hg.1

theorem mulVec_mem (hg : P.IsSymmetry g) {p : Fin d → ℝ} (hp : p ∈ P.vertices) :
    g *ᵥ p ∈ P.vertices :=
  hg.2 p hp

theorem one : P.IsSymmetry 1 :=
  ⟨one_mem _, fun p hp => by rwa [one_mulVec]⟩

theorem mul (hg : P.IsSymmetry g) (hh : P.IsSymmetry h) : P.IsSymmetry (g * h) :=
  ⟨mul_mem hg.1 hh.1, fun p hp => by rw [← mulVec_mulVec]; exact hg.2 _ (hh.2 p hp)⟩

/-- A symmetry maps the vertices onto the vertices (it is injective on a finite set). -/
theorem exists_mulVec_eq (hg : P.IsSymmetry g) {p : Fin d → ℝ} (hp : p ∈ P.vertices) :
    ∃ q ∈ P.vertices, g *ᵥ q = p := by
  obtain ⟨q, hq, h⟩ := Finset.surj_on_of_inj_on_of_card_le (fun q _ => g *ᵥ q)
    (fun q hq => hg.2 q hq) (fun a b _ _ hab => by
      have := congrArg (gᵀ *ᵥ ·) hab
      simpa [mulVec_mulVec, transpose_mul_self_of_mem_orthogonalGroup hg.1] using this)
    le_rfl p hp
  exact ⟨q, hq, h.symm⟩

theorem transpose (hg : P.IsSymmetry g) : P.IsSymmetry gᵀ := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact transpose_mul_self_of_mem_orthogonalGroup hg.1
  · obtain ⟨q, hq, rfl⟩ := hg.exists_mulVec_eq hp
    rwa [mulVec_mulVec, transpose_mul_self_of_mem_orthogonalGroup hg.1, one_mulVec]

/-- `-1` is a symmetry of a centrally symmetric polytope. -/
theorem neg_one (hP : ∀ p ∈ P.vertices, -p ∈ P.vertices) : P.IsSymmetry (-1) := by
  refine ⟨?_, fun p hp => by rw [neg_mulVec, one_mulVec]; exact hP p hp⟩
  rw [mem_orthogonalGroup_iff, transpose_neg, transpose_one, neg_mul_neg, mul_one]

/-- A symmetry maps the polar into itself: `p ⬝ (g x) = (gᵀ p) ⬝ x`. -/
theorem mulVec_mem_polar (hg : P.IsSymmetry g) {x : Fin d → ℝ} (hx : x ∈ P.polar) :
    g *ᵥ x ∈ P.polar := fun p hp => by
  rw [dotProduct_mulVec, ← mulVec_transpose]
  exact hx _ (hg.transpose.2 p hp)

end Polytope.IsSymmetry

/-- A matrix is fixed by its values on a spanning set. -/
theorem eq_of_mulVec_eq_of_span_eq_top {s : Set (Fin d → ℝ)} (hs : Submodule.span ℝ s = ⊤)
    {A B : Matrix (Fin d) (Fin d) ℝ} (h : ∀ v ∈ s, A *ᵥ v = B *ᵥ v) : A = B := by
  have hle : Submodule.span ℝ s ≤ LinearMap.ker (mulVecLin (A - B)) :=
    Submodule.span_le.mpr fun v hv => by simp [h v hv]
  rw [hs] at hle
  rw [← sub_eq_zero]
  apply ext_of_mulVec_single
  intro i
  have := LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := Pi.single i 1)))
  rwa [mulVecLin_apply, ← zero_mulVec (Pi.single i 1)] at this

/-- **Finitely many symmetries**, when the vertices span `ℝᵈ`: a symmetry is fixed by the
permutation it induces on the vertices. -/
theorem finite_isSymmetry (hspan : Submodule.span ℝ (P.vertices : Set (Fin d → ℝ)) = ⊤) :
    {g | P.IsSymmetry g}.Finite := by
  let f : Matrix (Fin d) (Fin d) ℝ → P.vertices → Fin d → ℝ := fun g v => g *ᵥ v
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine Set.Finite.subset (Set.Finite.pi (t := fun _ => (P.vertices : Set (Fin d → ℝ)))
      fun _ => P.vertices.finite_toSet) ?_
    rintro _ ⟨g, hg, rfl⟩ v -
    exact hg.2 v v.2
  · intro A _ B _ hAB
    exact eq_of_mulVec_eq_of_span_eq_top hspan fun v hv => congrFun hAB ⟨v, hv⟩

/-- An antipodal chain for `g Φ g'`, with `g, g'` symmetries, gives one for `Φ`: the points
`g' yᵢ`. -/
theorem Polytope.HasAntipodalChain.of_mul_mul {Φ g g' : Matrix (Fin d) (Fin d) ℝ}
    (hg : P.IsSymmetry g) (hg' : P.IsSymmetry g') (h : P.HasAntipodalChain (g * Φ * g')) :
    P.HasAntipodalChain Φ := by
  obtain ⟨k, y, hy, hcons, p, hp, hlast, hfirst⟩ := h
  have hdot := dotProduct_mulVec_mulVec_of_mem_orthogonalGroup hg'.1
  refine ⟨k, fun i => g' *ᵥ y i, fun i => ⟨hg'.mulVec_mem_polar (hy i).1, ?_⟩, fun i => ?_,
    g' *ᵥ p, hg'.2 p hp, by beta_reduce; rw [hdot, hlast], by
      beta_reduce; rw [← mulVec_neg, hdot, hfirst]⟩
  · beta_reduce
    have e : Φ *ᵥ (g' *ᵥ y i) = gᵀ *ᵥ ((g * Φ * g') *ᵥ y i) := by
      rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        transpose_mul_self_of_mem_orthogonalGroup hg.1, Matrix.one_mul]
    rw [e]
    exact hg.transpose.mulVec_mem_polar (hy i).2
  · obtain ⟨q, hq, h1, h2⟩ := hcons i
    exact ⟨g' *ᵥ q, hg'.2 q hq, by beta_reduce; rw [hdot, h1], by beta_reduce; rw [hdot, h2]⟩

end Nieuwland.HigherDimensions
