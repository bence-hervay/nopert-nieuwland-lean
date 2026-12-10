import HigherDimensions.Polytopes.cell24.Proof.Basic

/-!
# The 24-cell, generated

`Definition.lean` lists the 24 vertices one by one. The proof works with them in generated form,
as the points `a eᵢ + b eⱼ` with `i < j` and `a, b ∈ {1, -1}` (`generative`,
`mem_generative_iff`, used by `mem_vertices_iff` in `Geometry/Vertices.lean`). Here the two
forms are shown to agree (`vertices_eq_generative`, `polytope_eq_generative`).
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Classical in
/-- The 24-cell, generated: the convex hull of the points `a eᵢ + b eⱼ` with `i < j` and
`a, b ∈ {1, -1}`. -/
noncomputable def generative : Polytope 4 where
  vertices := Finset.univ.biUnion fun i : Fin 4 => Finset.univ.biUnion fun j : Fin 4 =>
    if i < j then
      {Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1,
        -Pi.single i 1 + Pi.single j 1, -Pi.single i 1 - Pi.single j 1}
    else ∅

/-- The generated points are the `a eᵢ + b eⱼ` with `i < j` and `a, b = ±1`. -/
theorem mem_generative_iff {v : V4} :
    v ∈ generative.vertices ↔ ∃ i j : Fin 4, i < j ∧ ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧
      (b = 1 ∨ b = -1) ∧ v = Pi.single i a + Pi.single j b := by
  simp only [generative, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, hv⟩
    split_ifs at hv with hij
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine ⟨i, j, hij, ?_⟩
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨1, 1, by simp, by simp, rfl⟩
      · exact ⟨1, -1, by simp, by simp, by rw [Pi.single_neg, sub_eq_add_neg]⟩
      · exact ⟨-1, 1, by simp, by simp, by rw [Pi.single_neg]⟩
      · exact ⟨-1, -1, by simp, by simp, by rw [Pi.single_neg, Pi.single_neg, sub_eq_add_neg]⟩
    · simp at hv
  · rintro ⟨i, j, hij, a, b, ha, hb, rfl⟩
    refine ⟨i, j, ?_⟩
    simp only [hij, ↓reduceIte]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [Pi.single_neg, sub_eq_add_neg]

/-- A vector of `ℝ⁴` is the literal of its coordinates. -/
theorem eq_vecCons4 (v : V4) : v = ![v 0, v 1, v 2, v 3] := by
  ext k
  fin_cases k <;> rfl

/-- **The listed vertices are the generated ones.**

Proof steps:
* Each listed point is `a eᵢ + b eⱼ`
* Each `a eᵢ + b eⱼ`, written out coordinate by coordinate, is a listed point -/
theorem vertices_eq_generative : polytope.vertices = generative.vertices := by
  ext v
  rw [mem_generative_iff]
  simp only [polytope, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, by decide, 1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 1, by decide, 1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 1, by decide, -1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 1, by decide, -1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 2, by decide, 1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 2, by decide, 1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 2, by decide, -1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 2, by decide, -1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 3, by decide, 1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 3, by decide, 1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 3, by decide, -1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨0, 3, by decide, -1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨1, 2, by decide, 1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨1, 2, by decide, 1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨1, 2, by decide, -1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨1, 2, by decide, -1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨1, 3, by decide, 1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨1, 3, by decide, 1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨1, 3, by decide, -1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨1, 3, by decide, -1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨2, 3, by decide, 1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨2, 3, by decide, 1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨2, 3, by decide, -1, 1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
    · exact ⟨2, 3, by decide, -1, -1, by norm_num, by norm_num, by ext k; fin_cases k <;> simp⟩
  · rintro ⟨i, j, hij, a, b, ha, hb, rfl⟩
    generalize hv : (Pi.single i a + Pi.single j b : V4) = v
    rw [eq_vecCons4 v]
    subst hv
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      norm_num [Pi.single_apply]

/-- **The 24-cell is its generated form.** -/
theorem polytope_eq_generative : polytope = generative :=
  calc polytope = ⟨polytope.vertices⟩ := rfl
    _ = ⟨generative.vertices⟩ := by rw [vertices_eq_generative]
    _ = generative := rfl

end Nieuwland.HigherDimensions.cell24.Proof
