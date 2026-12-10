import HigherDimensions.Polytopes.cell24.Proof.Basic
import HigherDimensions.Modules.Pose.Symmetries

/-!
# Symmetries of the 24-cell

`IsSymmetry` (in `Basic`): an orthogonal map that sends every vertex of `P` to a vertex of `P`.
The general facts (a group, finite, maps `Q` into itself) are in `Modules/Pose/Symmetries.lean`;
here: `HasAntipodalChain.of_mul_mul`, an antipodal chain for `g Φ g'` gives one for `Φ`.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Matrix

/-- An antipodal chain for `g Φ g'`, with `g, g'` symmetries, gives one for `Φ` (the points
`g' yᵢ`). -/
theorem HasAntipodalChain.of_mul_mul {Φ g g' : M4} (hg : IsSymmetry g) (hg' : IsSymmetry g')
    (h : HasAntipodalChain (g * Φ * g')) : HasAntipodalChain Φ :=
  Polytope.HasAntipodalChain.of_mul_mul hg hg' h

end Nieuwland.HigherDimensions.cell24.Proof
