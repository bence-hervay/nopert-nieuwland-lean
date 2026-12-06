import Modules.Check.Number.ThetaRoot
import Polyhedra.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof.FullDim

set_option linter.style.longLine false

/-!
# The canonical diminished hexagonal trapezohedron: the root `θ` of its coordinates

`θ` is a root of its polynomial, between two rationals: `Check.Root.theta_isRoot` for the data `root`
of `Proof/FullDim.lean`, whose enclosure of `c θ` lies between the rationals times `c` (the kernel
compares them).
-/

namespace Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof

@[inherit_doc] local notation "θ" => theta

theorem theta_isRoot :
    polyEval [400, 0, -1728, 0, 536, 0, -48, 0, 1] θ = 0 ∧
      (5.7920156810065629328307508193548 : ℝ) ≤ θ ∧
      θ ≤ (5.7920156810065629328307508193549 : ℝ) := by
  have h := Check.Root.theta_isRoot Polyhedra.OtherCanonicalDiminishedHexagonalTrapezohedronDim.root (a := 5.7920156810065629328307508193548) (b := 5.7920156810065629328307508193549) (by decide +kernel)
  push_cast at h
  exact h

end Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof
