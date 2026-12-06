import Modules.Check.Number.ThetaRoot
import Polyhedra.Other.RightKitePentagonalTrapezohedron.Proof.FullDim

set_option linter.style.longLine false

/-!
# The right kite pentagonal trapezohedron: the root `θ` of its coordinates

`θ` is a root of its polynomial, between two rationals: `Check.Root.theta_isRoot` for the data `root`
of `Proof/FullDim.lean`, whose enclosure of `c θ` lies between the rationals times `c` (the kernel
compares them).
-/

namespace Nieuwland.Other.RightKitePentagonalTrapezohedron.Proof

@[inherit_doc] local notation "θ" => theta

theorem theta_isRoot :
    polyEval [-4, 0, -2, 0, 1] θ = 0 ∧
      (1.7989074399478672722612275836242 : ℝ) ≤ θ ∧
      θ ≤ (1.7989074399478672722612275836243 : ℝ) := by
  have h := Check.Root.theta_isRoot Polyhedra.OtherRightKitePentagonalTrapezohedronDim.root (a := 1.7989074399478672722612275836242) (b := 1.7989074399478672722612275836243) (by decide +kernel)
  push_cast at h
  exact h

end Nieuwland.Other.RightKitePentagonalTrapezohedron.Proof
