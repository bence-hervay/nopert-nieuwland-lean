import HigherDimensions.Polytopes.CrossPolytope.Proof.Rupert

/-!
# The cross-polytope: the result

The `d`-dimensional cross-polytope is Rupert for every `d ≥ 2`.
-/

namespace Nieuwland.HigherDimensions.CrossPolytope

/-- **The `d`-dimensional cross-polytope is Rupert** for every `d ≥ 2`. -/
theorem isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert :=
  Proof.isRupert d hd

end Nieuwland.HigherDimensions.CrossPolytope
