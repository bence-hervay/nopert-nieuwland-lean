import HigherDimensions.Polytopes.cell24.Proof.Geometry.Vertices
import HigherDimensions.Polytopes.cell24.Code.Tables
import HigherDimensions.Modules.Check.Chain

/-!
# The checker's table of `P` lists the vertices of the 24-cell

`bodyTables.ListsVertices polytope`: the 24 integer rows of `pTable` are exactly the vertices
`a eᵢ + b eⱼ` (`i < j`, `a, b = ±1`) of `polytope`. Both directions are integer statements about the
table, checked by `decide` (`table_row_isVertex`, `vertex_mem_table`), and one cast lemma
(`pR_eq_of_intVertex`) brings them to `ℝ`.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Check Code

/-- The integer point `a eᵢ + b eⱼ`, coordinate `l`. -/
def intVertex (i j : Fin 4) (a b : ℤ) (l : Fin 4) : ℤ :=
  (if l = i then a else 0) + (if l = j then b else 0)

/-- Every row of the table is a point `a eᵢ + b eⱼ` with `i < j` and `a, b = ±1`. -/
theorem table_row_isVertex : ∀ k < 24, ∃ i j : Fin 4, i < j ∧ ∃ a ∈ ([1, -1] : List ℤ),
    ∃ b ∈ ([1, -1] : List ℤ), ∀ l : Fin 4, bodyTables.pv k l = intVertex i j a b l := by
  decide

/-- Every point `a eᵢ + b eⱼ` with `i < j` and `a, b = ±1` is a row of the table. -/
theorem vertex_mem_table : ∀ i j : Fin 4, i < j → ∀ a ∈ ([1, -1] : List ℤ),
    ∀ b ∈ ([1, -1] : List ℤ), ∃ k < 24, ∀ l : Fin 4, bodyTables.pv k l = intVertex i j a b l := by
  decide

/-- A row equal to the integer point `a eᵢ + b eⱼ` is the real point `a eᵢ + b eⱼ`. -/
theorem pR_eq_of_intVertex {k : ℕ} {i j : Fin 4} {a b : ℤ}
    (h : ∀ l : Fin 4, bodyTables.pv k l = intVertex i j a b l) :
    bodyTables.pR k = Pi.single i (a : ℝ) + Pi.single j (b : ℝ) := by
  funext l
  simp only [BodyTables.pR, h, intVertex, Pi.add_apply, Pi.single_apply]
  push_cast
  rfl

/-- **The table of `P` lists exactly the vertices of the 24-cell.** -/
theorem bodyTables_listsVertices : bodyTables.ListsVertices polytope := by
  intro v
  have hsize : bodyTables.p.size = 24 := rfl
  have sign_int {a : ℝ} (ha : a = 1 ∨ a = -1) : ∃ a' ∈ ([1, -1] : List ℤ), ((a' : ℤ) : ℝ) = a := by
    rcases ha with rfl | rfl
    exacts [⟨1, by simp, by simp⟩, ⟨-1, by simp, by simp⟩]
  have sign_real {a : ℤ} (ha : a ∈ ([1, -1] : List ℤ)) : (a : ℝ) = 1 ∨ (a : ℝ) = -1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp
  rw [mem_vertices_iff, hsize]
  constructor
  · rintro ⟨i, j, hij, a, b, ha, hb, rfl⟩
    obtain ⟨a', ha', rfl⟩ := sign_int ha
    obtain ⟨b', hb', rfl⟩ := sign_int hb
    obtain ⟨k, hk, hrow⟩ := vertex_mem_table i j hij a' ha' b' hb'
    exact ⟨k, hk, (pR_eq_of_intVertex hrow).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨i, j, hij, a, ha, b, hb, hrow⟩ := table_row_isVertex k hk
    exact ⟨i, j, hij, a, b, sign_real ha, sign_real hb, pR_eq_of_intVertex hrow⟩

end Nieuwland.HigherDimensions.cell24.Proof
