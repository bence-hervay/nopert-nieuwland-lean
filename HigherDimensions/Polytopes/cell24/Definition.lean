import HigherDimensions.Definitions.Polytopes

/-!
# The 24-cell

The polytope `cell24.polytope`: the convex hull of 24 points of `ℝ⁴`, the points `±eᵢ ± eⱼ` with
`i < j` (every permutation of `(±1, ±1, 0, 0)`; the roots of `D₄`). It is the regular 24-cell.
-/

namespace Nieuwland.HigherDimensions.cell24

open Classical in
/-- The 24-cell: the convex hull of these 24 points. One line for each pair of nonzero coordinates
(`0 1`, `0 2`, `0 3`, `1 2`, `1 3`, `2 3`), their signs in the order `+ +`, `+ -`, `- +`, `- -`. -/
noncomputable def polytope : Polytope 4 where
  vertices := [
    ![1, 1, 0, 0], ![1, -1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0],
    ![1, 0, 1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0],
    ![1, 0, 0, 1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 0, -1],
    ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0], ![0, -1, -1, 0],
    ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, -1, 0, -1],
    ![0, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, -1, -1]
  ].toFinset

end Nieuwland.HigherDimensions.cell24
