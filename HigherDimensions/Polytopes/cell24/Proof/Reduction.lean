import HigherDimensions.Polytopes.cell24.Proof.Geometry.Vertices
import HigherDimensions.Modules.NoFit.Reduction

/-!
# From a fit to an improper relative map (owner: geometry)

The generic reduction (`Modules/NoFit/Reduction.lean`) for the 24-cell, whose improper symmetry is
`negFirst = diag(-1, 1, 1, 1)` (`Geometry/Vertices.lean`).
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Matrix

/-- A symmetry can be put in front of the plug (`Polytope.fitsWith_mul_of_isSymmetry`). -/
theorem fitsWith_mul_of_isSymmetry {Φ r : M4} (hr : IsSymmetry r) (h : FitsWith Φ) :
    FitsWith (Φ * r) :=
  Polytope.fitsWith_mul_of_isSymmetry hr h

/-- If no improper orthogonal `Φ` fits, the 24-cell is a Nopert
(`Polytope.isNopert_of_forall_improper` with the symmetry `negFirst`). -/
theorem isNopert_of_forall_improper
    (h : ∀ Φ : M4, Φ ∈ orthogonalGroup (Fin 4) ℝ → Φ.det = -1 → ¬ FitsWith Φ) :
    polytope.IsNopert :=
  Polytope.isNopert_of_forall_improper isSymmetry_negFirst det_negFirst h

end Nieuwland.HigherDimensions.cell24.Proof
