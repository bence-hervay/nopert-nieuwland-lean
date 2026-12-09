import Polyhedra.Other.SteiningerYurkevich132.Proof.Nopert
import Polyhedra.Other.SteiningerYurkevich132.Proof.Theta

/-!
# The 132-Pentagon Polyhedron: the result

The 132-Pentagon Polyhedron is a Nopert: no copy of it fits through a hole in it.
-/

namespace Nieuwland.Other.SteiningerYurkevich132

open Notation

/-- **The 132-Pentagon Polyhedron is a Nopert**: it is not Rupert. -/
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
    polyEval [5/1189, -210/1189, 2155/1189, -4230/1189, 1] θ = 0 ∧
      (0.0821365024859431746289276542568 : ℝ) ≤ θ ∧
      θ ≤ (0.0821365024859431746289276542569 : ℝ) :=
  Proof.theta_isRoot

end Nieuwland.Other.SteiningerYurkevich132
