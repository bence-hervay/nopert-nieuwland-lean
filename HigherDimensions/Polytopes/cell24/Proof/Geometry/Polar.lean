import HigherDimensions.Polytopes.cell24.Proof.Geometry.Vertices
import HigherDimensions.Modules.NoFit.SupportFunctions

/-!
# The support function and the polar of the 24-cell

At the vertex `a eᵢ + b eⱼ` the value of `⬝ᵥ x` is `a xᵢ + b xⱼ`, at most `|xᵢ| + |xⱼ|` with
equality for the right signs. So the support function of the 24-cell is the sum of the two largest
`|xᵢ|` (`supportFun_le_iff`), and its polar `Q` is `{x | |xᵢ| + |xⱼ| ≤ 1 for all i ≠ j}`
(`mem_Q_iff`).
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Matrix

theorem single_add_single_dotProduct (i j : Fin 4) (a b : ℝ) (x : V4) :
    (Pi.single i a + Pi.single j b) ⬝ᵥ x = a * x i + b * x j := by
  rw [add_dotProduct, single_dotProduct, single_dotProduct]

/-- **The support function of the 24-cell is the sum of the two largest `|xᵢ|`**:
`h(x) ≤ c` iff `|xᵢ| + |xⱼ| ≤ c` for all `i ≠ j`. -/
theorem supportFun_le_iff {x : V4} {c : ℝ} :
    polytope.supportFun x ≤ c ↔ ∀ i j, i ≠ j → |x i| + |x j| ≤ c := by
  rw [Polytope.supportFun_le_iff vertices_nonempty]
  constructor
  · intro h i j hij
    have key {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * x i + b * x j ≤ c := by
      have := h _ (single_add_single_mem_vertices hij ha hb)
      rwa [single_add_single_dotProduct] at this
    rcases abs_cases (x i) with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rcases abs_cases (x j) with ⟨hj, -⟩ | ⟨hj, -⟩
    · linarith [key (Or.inl rfl) (Or.inl rfl)]
    · linarith [key (Or.inl rfl) (Or.inr rfl)]
    · linarith [key (Or.inr rfl) (Or.inl rfl)]
    · linarith [key (Or.inr rfl) (Or.inr rfl)]
  · intro h p hp
    obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := mem_vertices_iff.mp hp
    rw [single_add_single_dotProduct]
    have sign_le {s y : ℝ} (hs : s = 1 ∨ s = -1) : s * y ≤ |y| := by
      rcases hs with rfl | rfl
      · simpa using le_abs_self y
      · simpa using neg_le_abs y
    linarith [h i j hij.ne, sign_le (y := x i) ha, sign_le (y := x j) hb]

/-- **The polar of the 24-cell**: `x ∈ Q` iff `|xᵢ| + |xⱼ| ≤ 1` for all `i ≠ j`. -/
theorem mem_Q_iff {x : V4} : x ∈ Q ↔ ∀ i j, i ≠ j → |x i| + |x j| ≤ 1 :=
  (Polytope.mem_polar_iff vertices_nonempty).trans supportFun_le_iff

example : (![1, 0, 0, 0] : V4) ∈ Q := by
  rw [mem_Q_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

example : (![1 / 2, -1 / 2, 1 / 2, 1 / 2] : V4) ∈ Q := by
  rw [mem_Q_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | norm_num [abs_of_pos, abs_of_neg]

example : (![1, 1 / 2, 0, 0] : V4) ∉ Q := by
  rw [mem_Q_iff]
  intro h
  have := h 0 1 (by decide)
  norm_num at this

end Nieuwland.HigherDimensions.cell24.Proof
