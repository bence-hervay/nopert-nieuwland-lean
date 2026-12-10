import HigherDimensions.Modules.NoFit.Criterion
import HigherDimensions.Modules.NoFit.Reduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples: the no-fit criterion on the cube

The criterion of `Modules/NoFit` run end to end on the cube `[-1, 1]³` (vertices `(±1, ±1, ±1)`).
Its polar is the octahedron `|x₁| + |x₂| + |x₃| ≤ 1`, whose facets are `{p ⬝ᵥ x = 1}`, one for each
vertex `p` of the cube. For a matrix `Φ` the cube's improper maps are excluded in two ways:

- a reflection never fits (`not_fitsWith_of_isReflection`): here the mirror image in the plane
  `x₁ = 0`;
- an antipodal chain (`not_fitsWith_of_hasAntipodalChain`): for the quarter turn about the third
  axis, the two points `e₁, e₂` of the polar, joined along the facet of `(1, 1, 1)`, and `e₂, -e₁`
  along the facet of `(-1, 1, 1)`, form a path from `e₁` to `-e₁` on which the quarter turn does
  not enlarge the support function.

This file is not imported by any proof.
-/

namespace Nieuwland.HigherDimensions.NoFitExamples

open Matrix

open Classical in
/-- The cube `[-1, 1]³`. -/
noncomputable def cube : Polytope 3 where
  vertices := Fintype.piFinset fun _ => {-1, 1}

theorem mem_cube_iff {p : Fin 3 → ℝ} : p ∈ cube.vertices ↔ ∀ i, p i = -1 ∨ p i = 1 := by
  simp [cube, Fintype.mem_piFinset]

/-- The cube is centrally symmetric. -/
theorem cube_isCentrallySymmetric : cube.IsCentrallySymmetric := by
  intro v hv
  rw [mem_cube_iff] at hv ⊢
  intro i
  rcases hv i with h | h <;> simp [h]

theorem cube_nonempty : cube.vertices.Nonempty := ⟨fun _ => 1, mem_cube_iff.mpr fun _ => Or.inr rfl⟩

/-- A vertex `p` of the cube has `p ⬝ᵥ x ≤ |x₁| + |x₂| + |x₃|`. -/
theorem dotProduct_le_of_mem_cube {p : Fin 3 → ℝ} (hp : p ∈ cube.vertices) (x : Fin 3 → ℝ) :
    p ⬝ᵥ x ≤ |x 0| + |x 1| + |x 2| := by
  have h (i : Fin 3) : p i * x i ≤ |x i| := by
    rcases mem_cube_iff.mp hp i with h | h <;> rw [h]
    · linarith [neg_abs_le (x i)]
    · linarith [le_abs_self (x i)]
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

/-- The octahedron lies in the polar of the cube. -/
theorem mem_polar_of_abs_le {x : Fin 3 → ℝ} (hx : |x 0| + |x 1| + |x 2| ≤ 1) : x ∈ cube.polar :=
  fun _ hp => (dotProduct_le_of_mem_cube hp x).trans hx

/-! ## The polar and the support function -/

example : ![(1 : ℝ) / 3, 1 / 3, 1 / 3] ∈ cube.polar :=
  mem_polar_of_abs_le (by norm_num [abs_of_pos])

/-- `(1/2, 1/2, 1/2)` is outside the polar: the vertex `(1, 1, 1)` gives `3/2 > 1`. -/
example : ![(1 : ℝ) / 2, 1 / 2, 1 / 2] ∉ cube.polar := fun h => by
  have := h (fun _ => 1) (mem_cube_iff.mpr fun _ => Or.inr rfl)
  norm_num [dotProduct, Fin.sum_univ_three] at this

/-- The support function of the cube in the direction `(1, -2, 0)` is `3`. -/
example : cube.supportFun ![1, -2, 0] = 3 := by
  refine le_antisymm (Polytope.supportFun_le cube_nonempty fun p hp => ?_) ?_
  · exact (dotProduct_le_of_mem_cube hp _).trans (by norm_num)
  · have hv : ![(1 : ℝ), -1, 1] ∈ cube.vertices := mem_cube_iff.mpr fun i => by
      fin_cases i <;> simp
    have := cube.le_supportFun hv ![1, -2, 0]
    norm_num [dotProduct, Fin.sum_univ_three] at this
    linarith

/-! ## A reflection -/

/-- The mirror image in the plane `x₁ = 0`. -/
def mirror : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-1, 1, 1]

theorem isReflection_mirror : IsReflection mirror := by
  refine ⟨![1, 0, 0], fun h => by simpa using congrFun h 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mirror, vecMulVec, dotProduct, Fin.sum_univ_three]

/-- **The mirror image of the cube does not fit through the cube.** -/
theorem not_fitsWith_mirror : ¬ cube.FitsWith mirror :=
  Polytope.not_fitsWith_of_isReflection (n := 2) le_rfl cube_isCentrallySymmetric cube_nonempty
    isReflection_mirror

/-! ## An antipodal chain -/

/-- The quarter turn about the third axis: `e₁ ↦ e₂ ↦ -e₁`. -/
def quarterTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

theorem quarterTurn_mem_orthogonalGroup : quarterTurn ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarterTurn, mul_apply, Fin.sum_univ_three, one_apply]

/-- The chain `e₁, e₂`: both points and their quarter turns `e₂, -e₁` lie in the polar, `e₁, e₂`
on the facet of `(1, 1, 1)`, and `e₂, -e₁` on the facet of `(-1, 1, 1)`. -/
theorem hasAntipodalChain_quarterTurn : cube.HasAntipodalChain quarterTurn := by
  have hv (a b c : ℝ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) (hc : c = -1 ∨ c = 1) :
      ![a, b, c] ∈ cube.vertices := mem_cube_iff.mpr fun i => by
    fin_cases i <;> simpa
  refine ⟨1, ![![1, 0, 0], ![0, 1, 0]], fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;>
      exact ⟨mem_polar_of_abs_le (by norm_num),
        mem_polar_of_abs_le (by simp [quarterTurn, mulVec, dotProduct, Fin.sum_univ_three])⟩
  · fin_cases i
    exact ⟨![1, 1, 1], hv 1 1 1 (by norm_num) (by norm_num) (by norm_num),
      by simp [dotProduct, Fin.sum_univ_three], by simp [dotProduct, Fin.sum_univ_three]⟩
  · exact ⟨![-1, 1, 1], hv (-1) 1 1 (by norm_num) (by norm_num) (by norm_num),
      by simp [dotProduct, Fin.sum_univ_three], by simp [dotProduct, Fin.sum_univ_three]⟩

/-- **The quarter-turned cube does not fit through the cube.** -/
theorem not_fitsWith_quarterTurn : ¬ cube.FitsWith quarterTurn :=
  Polytope.not_fitsWith_of_hasAntipodalChain cube_isCentrallySymmetric
    quarterTurn_mem_orthogonalGroup hasAntipodalChain_quarterTurn

/-- The same chain excludes the identity: the cube does not fit through itself unmoved. -/
example : ¬ cube.FitsWith 1 := by
  refine Polytope.not_fitsWith_of_hasAntipodalChain cube_isCentrallySymmetric
    (one_mem _) ?_
  obtain ⟨k, y, hy, hstep, hlast⟩ := hasAntipodalChain_quarterTurn
  exact ⟨k, y, fun i => ⟨(hy i).1, by simpa using (hy i).1⟩, hstep, hlast⟩

/-! ## The blocking set -/

/-- For the identity every `z ≠ 0` is blocking: `h(z) ≤ h(z)`. -/
example {z : Fin 3 → ℝ} (hz : z ≠ 0) : z ∈ cube.blockingSet 1 := ⟨hz, by simp⟩

/-- `e₁` is blocking for the quarter turn: `h(e₂) = 1 = h(e₁)`. -/
example : ![1, 0, 0] ∈ cube.blockingSet quarterTurn := by
  refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
  have hq : quarterTurn *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
    ext i
    fin_cases i <;> simp [quarterTurn, mulVec, dotProduct, Fin.sum_univ_three]
  rw [hq]
  have h2 := cube.le_supportFun (mem_cube_iff.mpr fun _ => Or.inr rfl) ![1, 0, 0]
  norm_num [dotProduct, Fin.sum_univ_three] at h2
  exact Polytope.supportFun_le cube_nonempty fun p hp =>
    (dotProduct_le_of_mem_cube hp _).trans (le_trans (by norm_num) h2)

end Nieuwland.HigherDimensions.NoFitExamples
