import HigherDimensions.Modules.NoFit.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Support functions and polars of polytopes

The **support function** of a polytope `P`, `h_P(x) = max_{p ∈ P} p ⬝ᵥ x`, is the largest value of
`⬝ᵥ x` at a vertex (`Polytope.supportFun`); it bounds `⬝ᵥ x` on the whole hull
(`Polytope.dotProduct_le_supportFun`) and is attained at a vertex
(`Polytope.exists_mem_vertices_supportFun_eq`).

The polar of `P` (`Polytope.polar`, `Modules/NoFit/Basic.lean`) is the set `h_P ≤ 1`
(`Polytope.mem_polar_iff`), and it is convex (`Polytope.convex_polar`).
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {d : ℕ}

/-- The **support function** of `P`: `h_P(x) = max_{p ∈ P} p ⬝ᵥ x`, the largest value of `⬝ᵥ x`
at a vertex of `P` (and so on the hull, `Polytope.dotProduct_le_supportFun`). It is `0` when `P`
has no vertices. -/
noncomputable def Polytope.supportFun (P : Polytope d) (x : Fin d → ℝ) : ℝ :=
  ⨆ p : P.vertices, (p : Fin d → ℝ) ⬝ᵥ x

namespace Polytope

variable {P : Polytope d}

theorem le_supportFun {p : Fin d → ℝ} (hp : p ∈ P.vertices) (x : Fin d → ℝ) :
    p ⬝ᵥ x ≤ P.supportFun x :=
  le_ciSup (f := fun q : P.vertices => (q : Fin d → ℝ) ⬝ᵥ x) (Set.finite_range _).bddAbove
    ⟨p, hp⟩

theorem supportFun_le (hne : P.vertices.Nonempty) {x : Fin d → ℝ} {c : ℝ}
    (h : ∀ p ∈ P.vertices, p ⬝ᵥ x ≤ c) : P.supportFun x ≤ c :=
  haveI : Nonempty P.vertices := hne.to_subtype
  ciSup_le fun p => h p p.2

theorem supportFun_le_iff (hne : P.vertices.Nonempty) {x : Fin d → ℝ} {c : ℝ} :
    P.supportFun x ≤ c ↔ ∀ p ∈ P.vertices, p ⬝ᵥ x ≤ c :=
  ⟨fun h _ hp => (P.le_supportFun hp x).trans h, supportFun_le hne⟩

/-- The support function is attained at a vertex. -/
theorem exists_mem_vertices_supportFun_eq (hne : P.vertices.Nonempty) (x : Fin d → ℝ) :
    ∃ p ∈ P.vertices, p ⬝ᵥ x = P.supportFun x := by
  obtain ⟨p, hp, hmax⟩ := P.vertices.exists_max_image (· ⬝ᵥ x) hne
  exact ⟨p, hp, le_antisymm (P.le_supportFun hp x) (P.supportFun_le hne hmax)⟩

/-- `x ↦ y ⬝ᵥ x ≤ c` is a half-space, so a bound at the vertices holds on the hull. -/
theorem dotProduct_le_of_mem_hull {x : Fin d → ℝ} {c : ℝ} (h : ∀ p ∈ P.vertices, p ⬝ᵥ x ≤ c)
    {y : Fin d → ℝ} (hy : y ∈ P.hull) : y ⬝ᵥ x ≤ c := by
  have hconv : Convex ℝ {y : Fin d → ℝ | y ⬝ᵥ x ≤ c} :=
    convex_halfSpace_le ⟨fun a b => add_dotProduct a b x, fun r a => smul_dotProduct r a x⟩ c
  exact convexHull_min (fun p hp => h p hp) hconv hy

/-- The support function bounds `⬝ᵥ x` on the whole hull. -/
theorem dotProduct_le_supportFun {y : Fin d → ℝ} (hy : y ∈ P.hull) (x : Fin d → ℝ) :
    y ⬝ᵥ x ≤ P.supportFun x :=
  dotProduct_le_of_mem_hull (fun _ hp => P.le_supportFun hp x) hy

/-- The polar is the set `h_P ≤ 1`. -/
theorem mem_polar_iff (hne : P.vertices.Nonempty) {x : Fin d → ℝ} :
    x ∈ P.polar ↔ P.supportFun x ≤ 1 :=
  (supportFun_le_iff hne).symm

/-- A point of the polar has `y ⬝ᵥ x ≤ 1` on the whole hull. -/
theorem dotProduct_le_one_of_mem_polar {x : Fin d → ℝ} (hx : x ∈ P.polar) {y : Fin d → ℝ}
    (hy : y ∈ P.hull) : y ⬝ᵥ x ≤ 1 :=
  dotProduct_le_of_mem_hull hx hy

/-- The polar is convex: an intersection of half-spaces. -/
theorem convex_polar (P : Polytope d) : Convex ℝ P.polar := by
  have : P.polar = ⋂ p ∈ P.vertices, {x : Fin d → ℝ | p ⬝ᵥ x ≤ 1} := by
    ext x
    simp [Polytope.polar]
  rw [this]
  exact convex_iInter₂ fun p _ =>
    convex_halfSpace_le ⟨fun a b => dotProduct_add p a b, fun r a => dotProduct_smul r p a⟩ 1

end Polytope

/-! ## Example -/

open Classical in
/-- The polar of the square `[-1, 1]²` is the diamond `|x₁| + |x₂| ≤ 1`: it holds `(1/2, 1/2)` but
not `(1, 1/2)`; and the square's support function at `(1, -2)` is `3`, attained at `(1, -1)`. -/
example (sq : Polytope 2) (hsq : sq.vertices = {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}) :
    ![1 / 2, 1 / 2] ∈ sq.polar ∧ ![1, 1 / 2] ∉ sq.polar ∧ sq.supportFun ![1, -2] = 3 := by
  have hne : sq.vertices.Nonempty := ⟨![1, 1], by simp [hsq]⟩
  refine ⟨fun p hp => ?_, fun h => ?_, le_antisymm (Polytope.supportFun_le hne fun p hp => ?_) ?_⟩
  · simp only [hsq, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [dotProduct, Fin.sum_univ_two]
  · have := h ![1, 1] (by simp [hsq])
    norm_num [dotProduct, Fin.sum_univ_two] at this
  · simp only [hsq, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [dotProduct, Fin.sum_univ_two]
  · have := sq.le_supportFun (p := ![1, -1]) (by simp [hsq]) ![1, -2]
    norm_num [dotProduct, Fin.sum_univ_two] at this
    linarith

end Nieuwland.HigherDimensions
