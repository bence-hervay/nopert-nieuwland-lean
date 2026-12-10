import HigherDimensions.Polytopes.cell24.Proof.Pose.Chamber
import HigherDimensions.Polytopes.cell24.Proof.Geometry.VertexTable
import HigherDimensions.Modules.Pose.NormalForm
import HigherDimensions.Modules.Pose.SymmetryTable

/-!
# The walls of the chamber of the 24-cell's symmetry group

The walls of the `chamber` (`Pose/Chamber.lean`, `lam m ≥ 0`) are the mirrors of the reflections
`m₁ ↔ m₂`, `m₂ ↔ m₃`, `m₃ ↦ -m₃` and the reflection in `(1, -1, -1, -1)^⊥`, all symmetries of `P`
(`isSymmetry_reflection_wall`); `ρ = n + p + e + t = (7, 3, 2, 1)` is strictly inside. With the
vertices spanning `ℝ⁴` and `P = -P` this makes the symmetries of `P` a `Pose.ChamberGroup`
(`chamberGroup`), whose chamber is `chamber`.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Matrix Pose Check

/-- The normals of the chamber's walls: `lam m k = wall k ⬝ m` up to order. -/
def walls : List V4 :=
  [![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 0, 1], ![1, -1, -1, -1]]

/-- A point strictly inside the chamber, `n + p + e + t`. -/
def ρ : V4 := ![7, 3, 2, 1]

theorem pos_wall : ∀ α ∈ walls, 0 < α ⬝ᵥ ρ := by
  simp [walls, ρ, dotProduct, Fin.sum_univ_four]
  norm_num

/-- Each wall's reflection is a row `r` of `2 g` (row-major) that the symmetry table check
accepts. -/
theorem exists_row_of_wall : ∀ α ∈ walls,
    ∃ r, Code.bodyTables.symOkRow r = true ∧ reflection α = rowMatrix 1 r := by
  intro α hα
  simp only [walls, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl | rfl
  · refine ⟨#[2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2], by decide +kernel, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflection, rowMatrix, ent, vecMulVec_apply, dotProduct, Fin.sum_univ_four]
  · refine ⟨#[2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0], by decide +kernel, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflection, rowMatrix, ent, vecMulVec_apply, dotProduct, Fin.sum_univ_four]
  · refine ⟨#[2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, -2], by decide +kernel, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflection, rowMatrix, ent, vecMulVec_apply, dotProduct, Fin.sum_univ_four]
  · refine ⟨#[1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1], by decide +kernel, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflection, rowMatrix, ent, vecMulVec_apply, dotProduct, Fin.sum_univ_four]

/-- Example: the reflection in `(1, -1, -1, -1)^⊥` sends the vertex `e₁ + e₂` to the vertex
`e₀ - e₃` (`⟨α, v⟩ = -2`, `|α|² = 4`, so `s_α v = v + α`). -/
example : reflection ![1, -1, -1, -1] *ᵥ ![0, 1, 1, 0] = ![1, 0, 0, -1] := by
  ext i
  fin_cases i <;>
    norm_num [reflection, mulVec, dotProduct, Fin.sum_univ_four, vecMulVec_apply, one_apply]

/-- The walls' reflections are symmetries of the 24-cell. -/
theorem isSymmetry_reflection_wall : ∀ α ∈ walls, IsSymmetry (reflection α) := by
  intro α hα
  obtain ⟨r, hr, e⟩ := exists_row_of_wall α hα
  rw [e]
  exact BodyTables.isSymmetry_rowMatrix bodyTables_listsVertices hr

/-- The vertices of the 24-cell span `ℝ⁴`: `2 eᵢ = (eᵢ + eⱼ) + (eᵢ - eⱼ)`. -/
theorem span_vertices : Submodule.span ℝ (polytope.vertices : Set V4) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin 4)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
  have h1 := single_add_single_mem_vertices hij (Or.inl rfl) (Or.inl rfl)
  have h2 := single_add_single_mem_vertices hij (Or.inl rfl) (Or.inr rfl)
  have : Pi.basisFun ℝ (Fin 4) i =
      (1 / 2 : ℝ) • ((Pi.single i 1 + Pi.single j 1) + (Pi.single i 1 + Pi.single j (-1))) := by
    ext k
    by_cases hki : k = i
    · subst hki
      norm_num [Pi.single_apply, hij.symm]
    · by_cases hkj : k = j
      · subst hkj
        norm_num [Pi.single_apply, hki]
      · simp [hki, hkj]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span h1)
    (Submodule.subset_span h2))

/-- The symmetries of the 24-cell as a `Pose.ChamberGroup`. -/
noncomputable def chamberGroup : ChamberGroup :=
  polytope.chamberGroup span_vertices isCentrallySymmetric walls isSymmetry_reflection_wall ρ
    pos_wall

theorem chamberGroup_G : chamberGroup.G = {g | IsSymmetry g} := rfl

/-- The wall normals against `m`: the weights `lam m 1, lam m 2, lam m 3, lam m 0`. -/
theorem dotProduct_walls (m : V4) :
    ![0, 1, -1, 0] ⬝ᵥ m = m 1 - m 2 ∧ ![0, 0, 1, -1] ⬝ᵥ m = m 2 - m 3 ∧ ![0, 0, 0, 1] ⬝ᵥ m = m 3 ∧
      ![1, -1, -1, -1] ⬝ᵥ m = m 0 - m 1 - m 2 - m 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_four] <;> ring

theorem chamberGroup_chamber : chamberGroup.chamber = chamber := by
  ext m
  obtain ⟨e1, e2, e3, e4⟩ := dotProduct_walls m
  constructor
  · intro h
    have h1 := h ![0, 1, -1, 0] (by simp [chamberGroup, Polytope.chamberGroup, walls])
    have h2 := h ![0, 0, 1, -1] (by simp [chamberGroup, Polytope.chamberGroup, walls])
    have h3 := h ![0, 0, 0, 1] (by simp [chamberGroup, Polytope.chamberGroup, walls])
    have h4 := h ![1, -1, -1, -1] (by simp [chamberGroup, Polytope.chamberGroup, walls])
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    rw [e4] at h4
    intro k
    fin_cases k
    exacts [h4, h1, h2, h3]
  · intro h α hα
    simp only [chamberGroup, Polytope.chamberGroup, walls, List.mem_cons, List.not_mem_nil,
      or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl
    · rw [e1]; exact h 1
    · rw [e2]; exact h 2
    · rw [e3]; exact h 3
    · rw [e4]; exact h 0

/-- The chamber is a cone. -/
theorem smul_mem_chamber {t : ℝ} (ht : 0 ≤ t) {m : V4} (hm : m ∈ chamber) : t • m ∈ chamber := by
  have h0 : 0 ≤ m 0 - m 1 - m 2 - m 3 := hm 0
  have h1 : 0 ≤ m 1 - m 2 := hm 1
  have h2 : 0 ≤ m 2 - m 3 := hm 2
  have h3 : 0 ≤ m 3 := hm 3
  intro k
  fin_cases k
  · change 0 ≤ t * m 0 - t * m 1 - t * m 2 - t * m 3
    nlinarith
  · change 0 ≤ t * m 1 - t * m 2
    nlinarith
  · change 0 ≤ t * m 2 - t * m 3
    nlinarith
  · change 0 ≤ t * m 3
    positivity

/-- A nonzero point of the chamber has `m 0 > 0`. -/
theorem pos_zero_of_mem_chamber {m : V4} (hm : m ∈ chamber) (h0 : m ≠ 0) : 0 < m 0 := by
  have h1 : 0 ≤ m 0 - m 1 - m 2 - m 3 := hm 0
  have h2 : 0 ≤ m 1 - m 2 := hm 1
  have h3 : 0 ≤ m 2 - m 3 := hm 2
  have h4 : 0 ≤ m 3 := hm 3
  by_contra hneg
  apply h0
  funext i
  fin_cases i
  · change m 0 = 0
    linarith
  · change m 1 = 0
    linarith
  · change m 2 = 0
    linarith
  · change m 3 = 0
    linarith

end Nieuwland.HigherDimensions.cell24.Proof
