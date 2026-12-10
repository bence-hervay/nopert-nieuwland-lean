import HigherDimensions.Modules.Charts.Maps
import HigherDimensions.Modules.NoFit.Basic
import HigherDimensions.Modules.Pose.Quaternion

/-!
# What a certificate proves: the leaf claim and the roots of the atlas

The interface between the cover (`Modules/Charts/Cover.lean`) and the compiled certificate checks.
Every leaf of a root's tree of dyadic halvings proves, at every point `z` of its closed box in chart
`k`, one of four things (`LeafClaim`), with `(m, w) = (D.m k z, k.w z)`:

- **loop**: an antipodal chain for `phi m w`;
- **trace**: where the radius variables are positive, a proper symmetry `g` has
  `tr (phi m w * g) > tr (phi m w)`, so `phi m w` is not in normal form;
- **outside**: `m` is not in the chamber;
- **covered**: `z` lies in a zone of the chart, whose finer charts take over.

The leaves of a root tile its box, so the certificate of root `j` gives `RootOK P D j`: the claim at
every point of the box of `D.atlasRoot j`.
-/

namespace Nieuwland.HigherDimensions.Charts

open Matrix Pose

variable (P : Polytope 4) (D : ChartData)

/-- **The leaf claim** at a point `z` of chart `k`: a chain, a trace increase by a proper symmetry
where the radii are positive, a mirror outside the chamber, or a zone. -/
def LeafClaim (k : ChartKind) (z : ChartPoint) : Prop :=
  P.HasAntipodalChain (phi (D.m k z) (k.w z)) ∨
  (k.RadiiPos z → ∃ g, P.IsSymmetry g ∧ g.det = 1 ∧
    (phi (D.m k z) (k.w z)).trace < (phi (D.m k z) (k.w z) * g).trace) ∨
  D.m k z ∉ D.chamber ∨
  ∃ zone, D.InZone zone k z

/-- **Root `j` of the atlas is proved**: the leaf claim holds at every point of its box. -/
def RootOK (j : ℕ) : Prop :=
  ∀ k b, D.atlasRoot j = some (k, b) → ∀ z, b.Mem z → LeafClaim P D k z

end Nieuwland.HigherDimensions.Charts
