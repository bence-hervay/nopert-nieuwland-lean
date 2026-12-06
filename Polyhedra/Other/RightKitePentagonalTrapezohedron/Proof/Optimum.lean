import Modules.Pose.Optimum
import Polyhedra.Other.RightKitePentagonalTrapezohedron.Polynomials
import Polyhedra.Other.RightKitePentagonalTrapezohedron.Proof.Representatives
import Polyhedra.Other.RightKitePentagonalTrapezohedron.Proof.Pose

/-!
# The right kite pentagonal trapezohedron: the optimum

The join of the certificate's exact number (`Proof/Representatives.lean`: each of the
representatives' systems, one or several, has its one root at `ν`) and the pose root
(`Proof/Pose.lean`, from the same systems).
-/

namespace Nieuwland.Other.RightKitePentagonalTrapezohedron.Proof

open Notation

theorem fullDim : polyhedron.FullDim :=
  Polyhedra.otherRightKitePentagonalTrapezohedron_fullDim

theorem poseRoot : PolynomialSystem.IsPoseRoot polyhedron system (ν polyhedron) 41 32 50 :=
  Polyhedra.otherRightKitePentagonalTrapezohedron_pose_of_reps Polyhedra.otherRightKitePentagonalTrapezohedron_nu_reps_list

theorem isOptimum : polyhedron.IsOptimum system layout :=
  PolynomialSystem.IsPoseRoot.isOptimum fullDim poseRoot (by decide +kernel)

theorem isRupert : polyhedron.IsRupert :=
  Polyhedron.isRupert_of_one_lt_nieuwland fullDim isOptimum.one_lt

end Nieuwland.Other.RightKitePentagonalTrapezohedron.Proof
