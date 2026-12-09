import Modules.Pose.Optimum
import Polyhedra.Other.SteiningerYurkevich132.Proof.Certificate
import Polyhedra.Other.SteiningerYurkevich132.Proof.FullDim

/-!
# The 132-Pentagon Polyhedron: a Nopert

The certificate's theorem under the reader's names, and the Nieuwland number `1`.
-/

namespace Nieuwland.Other.SteiningerYurkevich132.Proof

open Notation

theorem fullDim : polyhedron.FullDim :=
  Polyhedra.externalSteiningerYurkevich132_fullDim

theorem isNopert : polyhedron.IsNopert :=
  Polyhedra.externalSteiningerYurkevich132_not_isRupert

theorem nieuwland_eq_one : ν polyhedron = 1 :=
  Polyhedron.nieuwland_eq_one_of_isNopert fullDim isNopert

end Nieuwland.Other.SteiningerYurkevich132.Proof
