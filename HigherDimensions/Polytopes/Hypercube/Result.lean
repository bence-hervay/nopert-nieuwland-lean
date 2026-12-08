import HigherDimensions.Polytopes.Hypercube.Proof.Rupert

/-!
# The hypercube: the result

The `d`-dimensional hypercube is Rupert for every `d ≥ 2`.
-/

namespace Nieuwland.HigherDimensions.Hypercube

/-- **The `d`-dimensional hypercube is Rupert** for every `d ≥ 2`. -/
theorem isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert :=
  Proof.isRupert d hd

end Nieuwland.HigherDimensions.Hypercube
