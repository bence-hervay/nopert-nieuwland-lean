import Definitions.Polyhedra
import Definitions.Polynomials

/-!
# The right kite pentagonal trapezohedron

The polyhedron `Other.RightKitePentagonalTrapezohedron.polyhedron`: the convex hull of 12 points,
with coordinates in `ℚ(θ)` (`polyEval c θ` is `∑ cᵢ θⁱ`).
-/

namespace Nieuwland.Other.RightKitePentagonalTrapezohedron

/-- `θ`: the largest root of
`-4 - 2 * x ^ 2 + x ^ 4`
in the interval `(7/4, 15/8)` (`realRoot`, `Definitions/Polynomials.lean`). -/
noncomputable def theta : ℝ :=
  realRoot [-4, 0, -2, 0, 1] (7/4) (15/8)

@[inherit_doc] local notation "θ" => theta

open Classical in
/-- The right kite pentagonal trapezohedron: the convex hull of these 12 points. -/
noncomputable def polyhedron : Polyhedron where
  vertices := [
    ![polyEval [0] θ, polyEval [1] θ, polyEval [0, 0, 1/2] θ],
    ![polyEval [0] θ, polyEval [-1] θ, polyEval [0, 0, -1/2] θ],
    ![polyEval [0] θ, polyEval [7/5, 2/5, -2/5, -2/5] θ, polyEval [-4/5, 6/5, 3/10, -1/5] θ],
    ![polyEval [0, -1, 0, 1/2] θ, polyEval [7/5, 2/5, -2/5, 1/10] θ, polyEval [-4/5, 1/5, 3/10, -1/5] θ],
    ![polyEval [0, 1, 0, -1/2] θ, polyEval [7/5, 2/5, -2/5, 1/10] θ, polyEval [-4/5, 1/5, 3/10, -1/5] θ],
    ![polyEval [0, 1] θ, polyEval [7/5, -3/5, -2/5, 1/10] θ, polyEval [-4/5, -4/5, 3/10, 3/10] θ],
    ![polyEval [0, -1] θ, polyEval [7/5, -3/5, -2/5, 1/10] θ, polyEval [-4/5, -4/5, 3/10, 3/10] θ],
    ![polyEval [0] θ, polyEval [-7/5, -2/5, 2/5, 2/5] θ, polyEval [4/5, -6/5, -3/10, 1/5] θ],
    ![polyEval [0, 1, 0, -1/2] θ, polyEval [-7/5, -2/5, 2/5, -1/10] θ, polyEval [4/5, -1/5, -3/10, 1/5] θ],
    ![polyEval [0, -1, 0, 1/2] θ, polyEval [-7/5, -2/5, 2/5, -1/10] θ, polyEval [4/5, -1/5, -3/10, 1/5] θ],
    ![polyEval [0, -1] θ, polyEval [-7/5, 3/5, 2/5, -1/10] θ, polyEval [4/5, 4/5, -3/10, -3/10] θ],
    ![polyEval [0, 1] θ, polyEval [-7/5, 3/5, 2/5, -1/10] θ, polyEval [4/5, 4/5, -3/10, -3/10] θ]].toFinset

end Nieuwland.Other.RightKitePentagonalTrapezohedron
