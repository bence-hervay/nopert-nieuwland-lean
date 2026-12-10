import HigherDimensions.Modules.NoFit.Basic
import HigherDimensions.Modules.Check.Code.Body

/-!
# Loop leaves give antipodal chains

The real-number side of a loop leaf, independent of the polynomials:

- `hasAntipodalChain_of_links`: facets `p₀, …, p_{K+1}` of the polar with `p_{K+1} = -p₀` and points
  `y_i` on the facets `p_i` and `p_{i+1}` with `y_i` and `Φ y_i` in the polar form an antipodal
  chain;
- `BodyTables`' real meaning (`pR`, `qR`), the hypothesis `ListsVertices` (the table of `P` lists
  exactly the vertices of `P`), and the Bool `qInPolar` (every vertex of `Q` satisfies every facet
  inequality), which give: a triangle of `triangleOf` lies on both facets, and a convex combination
  of its vertices is in the polar (`triangle_point`).
-/

namespace Nieuwland.HigherDimensions.Check

open Matrix

/-- **Links make a chain.** Facets `p 0, …, p (K + 1)` (vertices of `P`) with `p (K + 1) = -p 0` and
points `y i` (`i ≤ K`) on the facets `p i` and `p (i + 1)` with `y i` and `Φ y i` in the polar form
an antipodal chain for `Φ`. -/
theorem hasAntipodalChain_of_links {P : Polytope 4} {Φ : Matrix (Fin 4) (Fin 4) ℝ} (K : ℕ)
    (p : ℕ → Fin 4 → ℝ) (hp : ∀ i ≤ K + 1, p i ∈ P.vertices) (hanti : p (K + 1) = -p 0)
    (y : ℕ → Fin 4 → ℝ)
    (hy : ∀ i ≤ K, y i ∈ P.polar ∧ Φ *ᵥ y i ∈ P.polar ∧ p i ⬝ᵥ y i = 1 ∧ p (i + 1) ⬝ᵥ y i = 1) :
    P.HasAntipodalChain Φ := by
  refine ⟨K, fun i => y i, fun i => ⟨(hy i (by omega)).1, (hy i (by omega)).2.1⟩, ?_, ?_⟩
  · intro i
    refine ⟨p (i + 1), hp _ (by omega), (hy i (by omega)).2.2.2, ?_⟩
    have := (hy (i + 1) (by omega)).2.2.1
    simpa using this
  · refine ⟨p (K + 1), hp _ le_rfl, (hy K le_rfl).2.2.2, ?_⟩
    rw [hanti, neg_dotProduct_neg]
    exact (hy 0 (by omega)).2.2.1

namespace BodyTables

variable (B : BodyTables)

/-- Vertex `k` of `P` as a point of `ℝ⁴`. -/
def pR (k : ℕ) : Fin 4 → ℝ := fun i => (B.pv k i : ℝ)

/-- Vertex `k` of `Q` as a point of `ℝ⁴`. -/
noncomputable def qR (k : ℕ) : Fin 4 → ℝ := fun i => (B.qv k i : ℝ) / 2 ^ B.qExp

/-- The table of `P` lists exactly the vertices of `P`. -/
def ListsVertices (P : Polytope 4) : Prop :=
  ∀ v, v ∈ P.vertices ↔ ∃ k < B.p.size, v = B.pR k

/-- Every vertex of `Q` satisfies every facet inequality `p ⬝ q ≤ 1` (checked by `decide`). -/
def qInPolar : Bool :=
  (List.range B.q.size).all fun k => (List.range B.p.size).all fun f => B.dotPQ f k ≤ 2 ^ B.qExp

theorem pR_dotProduct_qR (f k : ℕ) : B.pR f ⬝ᵥ B.qR k = (B.dotPQ f k : ℝ) / 2 ^ B.qExp := by
  simp only [pR, qR, dotPQ, dotProduct, Fin.sum_univ_four]
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h0, h1, h2, h3]
  push_cast
  ring

variable {B}

theorem pR_mem_vertices {P : Polytope 4} (hB : B.ListsVertices P) {k : ℕ} (hk : k < B.p.size) :
    B.pR k ∈ P.vertices :=
  (hB _).2 ⟨k, hk, rfl⟩

/-- A vertex of `Q` is in the polar. -/
theorem qR_mem_polar {P : Polytope 4} (hB : B.ListsVertices P) (hq : B.qInPolar = true) {k : ℕ}
    (hk : k < B.q.size) : B.qR k ∈ P.polar := by
  intro v hv
  obtain ⟨f, hf, rfl⟩ := (hB v).1 hv
  simp only [qInPolar, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hq
  have h := hq k hk f hf
  rw [pR_dotProduct_qR, div_le_one (by positivity)]
  exact_mod_cast h

/-- The vertices of `triangleOf f g` lie on both facets. -/
theorem triangleOf_spec {f g a b c : ℕ} (h : B.triangleOf f g = some (a, b, c)) :
    f < B.p.size ∧ g < B.p.size ∧ ∀ k ∈ [a, b, c], k < B.q.size ∧
      B.pR f ⬝ᵥ B.qR k = 1 ∧ B.pR g ⬝ᵥ B.qR k = 1 := by
  unfold triangleOf at h
  split_ifs at h with hfg
  refine ⟨hfg.1, hfg.2, ?_⟩
  split at h
  · rename_i habc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    intro k hk
    have hk' : k ∈ B.commonVerts f g := by rw [habc]; exact hk
    simp only [commonVerts, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hk'
    obtain ⟨hks, hf, hg⟩ := hk'
    have h2 : (2 : ℝ) ^ B.qExp ≠ 0 := by positivity
    refine ⟨hks, ?_, ?_⟩
    · rw [pR_dotProduct_qR, hf]; push_cast; exact div_self h2
    · rw [pR_dotProduct_qR, hg]; push_cast; exact div_self h2
  · exact absurd h (by simp)

/-- **A point of a triangle.** Nonnegative weights `μ` of the triangle's vertices with sum `E > 0`
give the point `y = (Σ μⱼ qⱼ) / E` of the polar on both facets; if moreover every facet inequality
`p ⬝ Φ (Σ μⱼ qⱼ) ≤ E` holds, `Φ y` is in the polar too. -/
theorem triangle_point {P : Polytope 4} (hB : B.ListsVertices P) (hq : B.qInPolar = true)
    {f g a b c : ℕ} (ht : B.triangleOf f g = some (a, b, c)) {Φ : Matrix (Fin 4) (Fin 4) ℝ}
    (μ : Fin 3 → ℝ) (E : ℝ) (hμ : ∀ j, 0 ≤ μ j) (hE : 0 < E) (hsum : μ 0 + μ 1 + μ 2 = E)
    (hΦ : ∀ k < B.p.size,
      B.pR k ⬝ᵥ (Φ *ᵥ (μ 0 • B.qR a + μ 1 • B.qR b + μ 2 • B.qR c)) ≤ E) :
    let y := E⁻¹ • (μ 0 • B.qR a + μ 1 • B.qR b + μ 2 • B.qR c)
    y ∈ P.polar ∧ Φ *ᵥ y ∈ P.polar ∧ B.pR f ⬝ᵥ y = 1 ∧ B.pR g ⬝ᵥ y = 1 := by
  intro y
  obtain ⟨-, -, hv⟩ := triangleOf_spec ht
  have ha := hv a (by simp)
  have hb := hv b (by simp)
  have hc := hv c (by simp)
  have hE' : E ≠ 0 := hE.ne'
  have on_facet : ∀ p : Fin 4 → ℝ, p ⬝ᵥ B.qR a = 1 → p ⬝ᵥ B.qR b = 1 → p ⬝ᵥ B.qR c = 1 →
      p ⬝ᵥ y = 1 := by
    intro p h1 h2 h3
    simp only [y, dotProduct_smul, dotProduct_add, h1, h2, h3, smul_eq_mul, mul_one, hsum]
    exact inv_mul_cancel₀ hE'
  refine ⟨?_, ?_, on_facet _ ha.2.1 hb.2.1 hc.2.1, on_facet _ ha.2.2 hb.2.2 hc.2.2⟩
  · intro p hp
    have h1 := qR_mem_polar hB hq ha.1 p hp
    have h2 := qR_mem_polar hB hq hb.1 p hp
    have h3 := qR_mem_polar hB hq hc.1 p hp
    simp only [y, dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [inv_mul_le_iff₀ hE, ← hsum]
    nlinarith [hμ 0, hμ 1, hμ 2]
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := (hB p).1 hp
    simp only [y, mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [inv_mul_le_iff₀ hE, mul_one]
    exact hΦ k hk

end BodyTables

end Nieuwland.HigherDimensions.Check
