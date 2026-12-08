import Polyhedra.Other.LowestNuTriangularBipyramid.Definition
import Polyhedra.Other.LowestNuTriangularBipyramid.Certificates.Shared

set_option linter.style.longLine false

/-!
# The lowest nu triangular bipyramid: the certificate's points

The points of the certificate are the polyhedron's (cut from the certificate's shared data,
whose other modules do not name the polyhedron).
-/

namespace Nieuwland.Certs.NieuwlandOtherLowestNuTriangularBipyramid

open Check Cert

theorem eq_smul : Other.LowestNuTriangularBipyramid.polyhedron = (Polyhedron.ofPoints points).smul (1 / 2331186) := by
  refine Polyhedron.eq_smul_ofPoints rfl ?_
  simp only [Nieuwland.Other.LowestNuTriangularBipyramid.theta, points, List.map_cons, List.map_nil, pt0, pt1, pt2, pt3, pt4]

end Nieuwland.Certs.NieuwlandOtherLowestNuTriangularBipyramid
