import HigherDimensions.Polytopes.cell24.Proof.Reduction
import HigherDimensions.Polytopes.cell24.Proof.Criterion
import HigherDimensions.Polytopes.cell24.Proof.Cover

/-!
# The 24-cell is a Nopert: the chain of the proof

- `Reduction`: a fit gives an improper orthogonal `Φ` that fits, and so does `Φ r` for every
  symmetry `r`;
- `Criterion`: an antipodal chain or a reflection excludes a fit;
- `Cover`: every improper `Φ` such that no `Φ r` is a reflection has an antipodal chain, given that
  every root of the atlas is checked (`RootOK`).

The checked roots are the hypothesis here; the certificate library
(`HigherDimensions.Certificates.cell24`, compiled checks by `native_decide`) proves it and states
the result without hypotheses.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Charts

/-- **The 24-cell is a Nopert**, given the checked roots of its atlas. -/
theorem isNopert_of_rootOK (hcert : ∀ j, j < chartData.atlasSize → RootOK polytope chartData j) :
    polytope.IsNopert :=
  isNopert_of_forall_improper fun Φ hΦ hdet => by
    by_cases hr : ∃ r, IsSymmetry r ∧ IsReflection (Φ * r)
    · obtain ⟨r, hrs, hrr⟩ := hr
      exact fun hfit => not_fitsWith_of_isReflection hrr (fitsWith_mul_of_isSymmetry hrs hfit)
    · push_neg at hr
      exact not_fitsWith_of_hasAntipodalChain hΦ (hasAntipodalChain_of_improper hcert hΦ hdet hr)

end Nieuwland.HigherDimensions.cell24.Proof
