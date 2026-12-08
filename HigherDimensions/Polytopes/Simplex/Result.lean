import HigherDimensions.Polytopes.Simplex.Proof.Rupert

/-!
# The regular simplex: the result

The regular `d`-simplex is Rupert for every `d ≥ 2`.
-/

namespace Nieuwland.HigherDimensions.Simplex

/-- **The regular `d`-simplex is Rupert** for every `d ≥ 2`. -/
theorem isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert :=
  Proof.isRupert d hd

end Nieuwland.HigherDimensions.Simplex
