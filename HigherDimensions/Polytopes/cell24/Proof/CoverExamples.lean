import HigherDimensions.Polytopes.cell24.Proof.Cover

/-!
# Examples: one root box of the 24-cell's atlas, and what the cover makes of it

Documentation that compiles (not imported by the proof). The atlas (`chartData.atlasRoot`) lists
463,040 root boxes, each a chart kind and a box of its six coordinates. Root `0` is the first
polar root box of face `0`: the polar cell `(a, b, c) ∈ [0, 1/8]³`, `s ∈ [0, 1/8]` and
`v ∈ [-1, 0]²`. A point of it, its pose `phi m w`, and how the checked tree of the root and the
cover theorem give that pose a chain, follow.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Charts Pose

/-! ## The atlas -/

/-- 65 polar cells of width `1/8` meet the chamber `a + b + c ≤ 1`, `a ≥ b ≥ c ≥ 0` (of the
`8 × 4 × 4` in the polar chart's range), each split into `8 × 2 × 2` root boxes in `(s, v)`. -/
example : chartData.polarCells.length = 65 := by decide +kernel

example : chartData.polarRootsPerFace = 2080 := by decide +kernel

/-- Root `0` is a polar box of face `0`; root `6 * 2080 = 12480`, the first zoom root, is a box of
the near patch of edge `np` (rays `0, 1`) on face `0`. -/
example : (chartData.atlasRoot 0).map Prod.fst = some (.polar 0) := by decide +kernel

example : (chartData.atlasRoot 12480).map Prod.fst = some (.edge 0 0 .near) := by decide +kernel

/-- The domain of a polar chart: `(a, b, c) ∈ [0, 1] × [0, 1/2]²` (containing the chamber's section
`m₀ = 1`), `s ∈ [0, 1]`, `v ∈ [-1, 1]²`. -/
example (z : ChartPoint) : chartData.InDomain (.polar 0) z ↔
    (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1 / 2) ∧ (0 ≤ z 2 ∧ z 2 ≤ 1 / 2) ∧
      (0 ≤ z 3 ∧ z 3 ≤ 1) ∧ (-1 ≤ z 4 ∧ z 4 ≤ 1) ∧ (-1 ≤ z 5 ∧ z 5 ≤ 1) := by
  have h : chartData.polarRange = ![8, 4, 4] := by
    funext i
    fin_cases i <;> rfl
  rw [ChartData.inDomain_polar, h]
  norm_num

/-! ## A point of root box `0` -/

/-- The point `(a, b, c, s, v₁, v₂) = (1/16, 1/16, 1/16, 1/16, -1/2, -1/2)`. -/
noncomputable abbrev z₀ : ChartPoint := ![1 / 16, 1 / 16, 1 / 16, 1 / 16, -1 / 2, -1 / 2]

/-- The first polar cell is `(a, b, c) ∈ [0, 1/8]³`. -/
theorem polarCells_getD_zero :
    (chartData.polarCells.getD (0 / 32) fun _ => 0) = ChartData.cell3 0 0 0 := by
  funext i
  revert i
  decide +kernel

/-- Root `0` is the polar box `0` of face `0`. -/
theorem atlasRoot_zero : chartData.atlasRoot 0 = some (.polar 0, chartData.polarBox 0) := by
  have h : 0 < 6 * chartData.polarRootsPerFace := by decide +kernel
  simp [ChartData.atlasRoot, h]

/-- `z₀` lies in root box `0`. -/
theorem z₀_mem : (chartData.polarBox 0).Mem z₀ := by
  intro i
  simp only [ChartData.polarBox, polarCells_getD_zero]
  fin_cases i <;> norm_num [ChartData.cell3, z₀]

/-- Its mirror is `m = (1, a, b, c)`, in the chamber; on face `0` its Cayley vector is
`w = s (1, v₁, v₂) = (1/16, -1/32, -1/32)`. -/
example : chartData.m (.polar 0) z₀ = ![1, 1 / 16, 1 / 16, 1 / 16] := rfl

example : chartData.m (.polar 0) z₀ ∈ chartData.chamber := by
  rw [← chamber_eq_chartData_chamber]
  intro k
  fin_cases k <;> norm_num [lam, ChartData.m, z₀]

example : (ChartKind.polar 0).w z₀ = ![1 / 16, -1 / 32, -1 / 32] := by
  have ha : faceAxis 0 = 0 := by decide
  have hs : faceSign 0 = 1 := by decide
  have h1 : faceOther 0 0 = 1 := by decide
  have h2 : faceOther 0 1 = 2 := by decide
  ext i
  fin_cases i <;> norm_num [ChartKind.w, ChartKind.s, ChartKind.v, ChartKind.face, faceW, faceDir,
    ha, hs, h1, h2, z₀]

/-! ## From a checked root to a chain -/

/-- The certificate of root `0` (its tree of halvings, every leaf checked) gives the leaf claim at
every point of its box, `z₀` included: a chain, a trace increase, a mirror outside the chamber, or a
zone. -/
example (h : RootOK polytope chartData 0) : LeafClaim polytope chartData (.polar 0) z₀ :=
  h _ _ atlasRoot_zero _ z₀_mem

/-- With every root checked, the cover theorem turns the leaf claims into a chain for every pose in
normal form: here `phi m w` at `z₀`, if no proper symmetry increases its trace. -/
example (hcert : ∀ j, j < chartData.atlasSize → RootOK polytope chartData j)
    (ht : IsTraceMaximal (phi ![1, 1 / 16, 1 / 16, 1 / 16] ![1 / 16, -1 / 32, -1 / 32])) :
    HasAntipodalChain (phi ![1, 1 / 16, 1 / 16, 1 / 16] ![1 / 16, -1 / 32, -1 / 32]) := by
  refine Charts.hasAntipodalChain_phi chartData_valid hcert ?_ rfl ?_ ?_ ht
  · rw [← chamber_eq_chartData_chamber]
    intro k
    fin_cases k <;> norm_num [lam]
  · intro i
    fin_cases i <;> norm_num
  · intro h
    have := congrFun h 0
    norm_num at this

end Nieuwland.HigherDimensions.cell24.Proof
