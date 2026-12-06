import Modules.Pose.Optimum
import Polyhedra.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof.Certificate
import Polyhedra.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof.FullDim

/-!
# The canonical diminished hexagonal trapezohedron: a Nopert

The certificate's theorem under the reader's names, and the Nieuwland number `1`.
-/

namespace Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof

open Notation

theorem fullDim : polyhedron.FullDim :=
  Polyhedra.otherCanonicalDiminishedHexagonalTrapezohedron_fullDim

theorem isNopert : polyhedron.IsNopert :=
  Polyhedra.otherCanonicalDiminishedHexagonalTrapezohedron_not_isRupert

theorem nieuwland_eq_one : ν polyhedron = 1 :=
  Polyhedron.nieuwland_eq_one_of_isNopert fullDim isNopert

end Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron.Proof
