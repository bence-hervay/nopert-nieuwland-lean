import Modules.Pose.Optimum
import Polyhedra.Other.LowestNuTriangularBipyramid.Polynomials
import Polyhedra.Other.LowestNuTriangularBipyramid.Proof.Representatives
import Polyhedra.Other.LowestNuTriangularBipyramid.Proof.Pose

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# The lowest nu triangular bipyramid: the optimum

The join of the certificate's exact number (`Proof/Representatives.lean`: each of the
representatives' systems, one or several, has its one root at `ν`) and the pose root
(`Proof/Pose.lean`, from the same systems).
-/

namespace Nieuwland.Other.LowestNuTriangularBipyramid.Proof

open Notation

theorem fullDim : polyhedron.FullDim :=
  Polyhedra.otherLowestNuTriangularBipyramid_fullDim

theorem poseRoot : PolynomialSystem.IsPoseRoot polyhedron system (ν polyhedron) 42 33 51 :=
  Polyhedra.otherLowestNuTriangularBipyramid_pose_of_reps Polyhedra.otherLowestNuTriangularBipyramid_nu_reps_list

theorem isOptimum : polyhedron.IsOptimum system layout :=
  PolynomialSystem.IsPoseRoot.isOptimum fullDim poseRoot (by decide +kernel)

theorem isRupert : polyhedron.IsRupert :=
  Polyhedron.isRupert_of_one_lt_nieuwland fullDim isOptimum.one_lt

end Nieuwland.Other.LowestNuTriangularBipyramid.Proof
