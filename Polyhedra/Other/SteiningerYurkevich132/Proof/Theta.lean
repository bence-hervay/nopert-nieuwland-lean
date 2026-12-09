import Modules.Check.Number.ThetaRoot
import Polyhedra.Other.SteiningerYurkevich132.Proof.FullDim

set_option linter.style.longLine false

/-!
# The 132-Pentagon Polyhedron: the root `θ` of its coordinates

`θ` is a root of its polynomial, between two rationals: `Check.Root.theta_isRoot` for the data `root`
of `Proof/FullDim.lean`, whose enclosure of `c θ` lies between the rationals times `c` (the kernel
compares them).
-/

namespace Nieuwland.Other.SteiningerYurkevich132.Proof

@[inherit_doc] local notation "θ" => theta

theorem theta_isRoot :
    polyEval [5/1189, -210/1189, 2155/1189, -4230/1189, 1] θ = 0 ∧
      (0.0821365024859431746289276542568 : ℝ) ≤ θ ∧
      θ ≤ (0.0821365024859431746289276542569 : ℝ) := by
  have h := Check.Root.theta_isRoot Polyhedra.ExternalSteiningerYurkevich132Dim.root (a := 0.0821365024859431746289276542568) (b := 0.0821365024859431746289276542569) (by decide +kernel)
  push_cast at h
  exact h

end Nieuwland.Other.SteiningerYurkevich132.Proof
