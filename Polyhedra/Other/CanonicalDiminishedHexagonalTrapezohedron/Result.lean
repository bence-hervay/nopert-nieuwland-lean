import Polyhedra.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof.Nopert
import Polyhedra.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof.Theta

/-!
# The canonical diminished hexagonal trapezohedron: the result

The canonical diminished hexagonal trapezohedron is a Nopert: no copy of it fits through a hole in
it. -/

namespace Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron

open Notation

/-- **The canonical diminished hexagonal trapezohedron is a Nopert**: it is not Rupert. -/
theorem isNopert : polyhedron.IsNopert :=
  Proof.isNopert

/-- Its Nieuwland number is `1`: every smaller copy of the polyhedron fits through it, and no
larger one does. -/
theorem nieuwland_eq_one : ν polyhedron = 1 :=
  Proof.nieuwland_eq_one

/-- **The polyhedron is full-dimensional**: its hull has an interior point (its points do not
lie in a plane). -/
theorem interior_nonempty : (interior polyhedron.hull).Nonempty :=
  Proof.fullDim

@[inherit_doc] local notation "θ" => theta

/-- **`θ` is a root of its polynomial**, and it lies between these two rationals, which are at most
`2 ^ -100` apart. -/
theorem theta_isRoot :
    polyEval [400, 0, -1728, 0, 536, 0, -48, 0, 1] θ = 0 ∧
      (5.7920156810065629328307508193548 : ℝ) ≤ θ ∧
      θ ≤ (5.7920156810065629328307508193549 : ℝ) :=
  Proof.theta_isRoot

end Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron
