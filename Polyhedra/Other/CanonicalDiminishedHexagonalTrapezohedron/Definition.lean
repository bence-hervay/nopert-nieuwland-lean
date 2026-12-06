import Definitions.Polyhedra
import Definitions.Polynomials

/-!
# The canonical diminished hexagonal trapezohedron

The polyhedron `Other.CanonicalDiminishedHexagonalTrapezohedron.polyhedron`: the convex hull of 13
points, with coordinates in `ℚ(θ)` (`polyEval c θ` is `∑ cᵢ θⁱ`). -/

namespace Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron

/-- `θ`: the largest root of
`400 - 1728 * x ^ 2 + 536 * x ^ 4 - 48 * x ^ 6 + x ^ 8`
in the interval `(57/10, 59/10)` (`realRoot`, `Definitions/Polynomials.lean`). -/
noncomputable def theta : ℝ :=
  realRoot [400, 0, -1728, 0, 536, 0, -48, 0, 1] (57/10) (59/10)

@[inherit_doc] local notation "θ" => theta

open Classical in
/-- The canonical diminished hexagonal trapezohedron: the convex hull of these 13 points. -/
noncomputable def polyhedron : Polyhedron where
  vertices := [
    ![polyEval [0] θ, polyEval [0] θ, polyEval [0, -469/80, 0, 377/160, 0, -71/320, 0, 3/640] θ],
    ![polyEval [0, -67/20, 0, 159/200, 0, -1/16, 0, 1/800] θ, polyEval [0] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ],
    ![polyEval [0, -67/40, 0, 159/400, 0, -1/32, 0, 1/1600] θ, polyEval [-7/4, 0, 79/50, 0, -17/80, 0, 1/200] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ],
    ![polyEval [0, 67/40, 0, -159/400, 0, 1/32, 0, -1/1600] θ, polyEval [-7/4, 0, 79/50, 0, -17/80, 0, 1/200] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ],
    ![polyEval [0, 67/20, 0, -159/200, 0, 1/16, 0, -1/800] θ, polyEval [0] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ],
    ![polyEval [0, 67/40, 0, -159/400, 0, 1/32, 0, -1/1600] θ, polyEval [7/4, 0, -79/50, 0, 17/80, 0, -1/200] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ],
    ![polyEval [0, -67/40, 0, 159/400, 0, -1/32, 0, 1/1600] θ, polyEval [7/4, 0, -79/50, 0, 17/80, 0, -1/200] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ],
    ![polyEval [0, -69/35, 0, 139/280, 0, -3/70, 0, 1/1120] θ, polyEval [-39/56, 0, 75/112, 0, -3/32, 0, 1/448] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ],
    ![polyEval [0] θ, polyEval [-39/28, 0, 75/56, 0, -3/16, 0, 1/224] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ],
    ![polyEval [0, 69/35, 0, -139/280, 0, 3/70, 0, -1/1120] θ, polyEval [-39/56, 0, 75/112, 0, -3/32, 0, 1/448] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ],
    ![polyEval [0, 69/35, 0, -139/280, 0, 3/70, 0, -1/1120] θ, polyEval [39/56, 0, -75/112, 0, 3/32, 0, -1/448] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ],
    ![polyEval [0] θ, polyEval [39/28, 0, -75/56, 0, 3/16, 0, -1/224] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ],
    ![polyEval [0, -69/35, 0, 139/280, 0, -3/70, 0, 1/1120] θ, polyEval [39/56, 0, -75/112, 0, 3/32, 0, -1/448] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ]].toFinset

end Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron
