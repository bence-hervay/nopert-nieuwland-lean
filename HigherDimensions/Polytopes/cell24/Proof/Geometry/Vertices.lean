import HigherDimensions.Polytopes.cell24.Proof.Geometry.Generative
import HigherDimensions.Modules.NoFit.CentralSymmetry

/-!
# The vertices of the 24-cell

- `mem_vertices_iff`: the vertices are the points `a eᵢ + b eⱼ` with `i < j` and `a, b = ±1`;
- `isCentrallySymmetric`: `-v` is a vertex with `v`;
- `vertices_nonempty`;
- `negFirst = diag(-1, 1, 1, 1)`: an improper orthogonal map that sends vertices to vertices.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Matrix

/-- **The vertices of the 24-cell** are the points `a eᵢ + b eⱼ` with `i < j` and `a, b = ±1`. -/
theorem mem_vertices_iff {v : V4} :
    v ∈ polytope.vertices ↔ ∃ i j : Fin 4, i < j ∧ ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧
      (b = 1 ∨ b = -1) ∧ v = Pi.single i a + Pi.single j b := by
  rw [vertices_eq_generative]
  exact mem_generative_iff

/-- A point `a eᵢ + b eⱼ` with `i ≠ j` and `a, b = ±1` is a vertex (in either order of `i, j`). -/
theorem single_add_single_mem_vertices {i j : Fin 4} (hij : i ≠ j) {a b : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) : Pi.single i a + Pi.single j b ∈ polytope.vertices := by
  rcases hij.lt_or_gt with h | h
  · exact mem_vertices_iff.mpr ⟨i, j, h, a, b, ha, hb, rfl⟩
  · exact mem_vertices_iff.mpr ⟨j, i, h, b, a, hb, ha, add_comm _ _⟩

/-- **The 24-cell is centrally symmetric.** -/
theorem isCentrallySymmetric : polytope.IsCentrallySymmetric := by
  intro v hv
  obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := mem_vertices_iff.mp hv
  refine mem_vertices_iff.mpr ⟨i, j, hij, -a, -b, ?_, ?_, by rw [neg_add, Pi.single_neg,
    Pi.single_neg]⟩
  · rcases ha with rfl | rfl <;> simp
  · rcases hb with rfl | rfl <;> simp

theorem vertices_nonempty : polytope.vertices.Nonempty :=
  ⟨_, single_add_single_mem_vertices (i := 0) (j := 1) (by decide) (Or.inl rfl) (Or.inl rfl)⟩

/-- The signs of `negFirst`. -/
def negFirstSigns : Fin 4 → ℝ := ![-1, 1, 1, 1]

lemma negFirstSigns_eq (i : Fin 4) : negFirstSigns i = 1 ∨ negFirstSigns i = -1 := by
  fin_cases i <;> simp [negFirstSigns]

/-- The reflection `diag(-1, 1, 1, 1)` in the hyperplane `x₀ = 0`: a symmetry of the 24-cell. -/
def negFirst : M4 := diagonal negFirstSigns

theorem negFirst_mem_orthogonalGroup : negFirst ∈ orthogonalGroup (Fin 4) ℝ := by
  rw [mem_orthogonalGroup_iff, negFirst, diagonal_transpose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  rcases negFirstSigns_eq i with h | h <;> simp [h]

theorem det_negFirst : negFirst.det = -1 := by
  simp [negFirst, det_diagonal, Fin.prod_univ_four, negFirstSigns]

/-- `negFirst` sends every vertex to a vertex. -/
theorem negFirst_mulVec_mem_vertices {v : V4} (hv : v ∈ polytope.vertices) :
    negFirst *ᵥ v ∈ polytope.vertices := by
  obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := mem_vertices_iff.mp hv
  rw [negFirst, mulVec_add, diagonal_mulVec_single, diagonal_mulVec_single]
  have sign_mul {s c : ℝ} (hs : s = 1 ∨ s = -1) (hc : c = 1 ∨ c = -1) : s * c = 1 ∨ s * c = -1 := by
    rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
  exact single_add_single_mem_vertices hij.ne (sign_mul (negFirstSigns_eq i) ha)
    (sign_mul (negFirstSigns_eq j) hb)

/-- `negFirst = diag(-1, 1, 1, 1)` is a symmetry of the 24-cell. -/
theorem isSymmetry_negFirst : IsSymmetry negFirst :=
  ⟨negFirst_mem_orthogonalGroup, fun _ => negFirst_mulVec_mem_vertices⟩

end Nieuwland.HigherDimensions.cell24.Proof
