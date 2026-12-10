import HigherDimensions.Certificates.cell24.All
import HigherDimensions.Polytopes.cell24.Proof.Nopert

/-!
# The 24-cell: the result

The 24-cell is a Nopert: it does not fit through itself.

Built with the certificate library (`lake build cell24Certificates`, after the generated certificate
modules `HigherDimensions.Certificates.cell24`), not by a plain `lake build`.
-/

namespace Nieuwland.HigherDimensions.cell24

/-- **The 24-cell is a Nopert.** -/
theorem isNopert : polytope.IsNopert :=
  Proof.isNopert_of_rootOK Certificates.cell24.allRootsOK

end Nieuwland.HigherDimensions.cell24
