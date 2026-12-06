import Polyhedra.Other.RightKitePentagonalTrapezohedron.Proof.Optimum
import Polyhedra.Other.RightKitePentagonalTrapezohedron.Proof.Enclosure
import Polyhedra.Other.RightKitePentagonalTrapezohedron.Proof.Theta

/-!
# The right kite pentagonal trapezohedron: the result

The right kite pentagonal trapezohedron is Rupert, and its Nieuwland number and an optimal pose are
the one root of the polynomial system `system` (`Polynomials.lean`); `enclosure` holds them to
within `2 ^ -100`. -/

namespace Nieuwland.Other.RightKitePentagonalTrapezohedron

open Notation

/-- **The right kite pentagonal trapezohedron is Rupert.** -/
theorem isRupert : polyhedron.IsRupert :=
  Proof.isRupert

/-- **The optimum of the right kite pentagonal trapezohedron.** The system `system` has exactly one
root in its box; at the root the first variable is the Nieuwland number `ν polyhedron`, which is
greater than `1`, and the variables of `layout` are rotations `R₁`, `R₂` and a translation `t` with
which the polyhedron scaled by `ν polyhedron` fits weakly through itself; no larger copy fits
through it (`Polyhedron.IsOptimum`, `Definitions/Optimum.lean`). -/
theorem isOptimum : polyhedron.IsOptimum system layout :=
  Proof.isOptimum

/-- The system has exactly one root in its box (a part of `isOptimum`). -/
theorem hasUniqueRoot : system.HasUniqueRoot :=
  isOptimum.uniqueRoot

/-- The Nieuwland number is greater than `1` (a part of `isOptimum`). -/
theorem one_lt_nieuwland : 1 < ν polyhedron :=
  isOptimum.one_lt

/-- Rational intervals for the optimum: for the Nieuwland number `ν` and for the entries of an
optimal pose, the plug's rotation `R₁`, the hole's rotation `R₂` and the translation `t` (the
variables of `layout`, in the order of `PoseLayout.variables`). -/
def enclosure : List (ℚ × ℚ) :=
  [(1.0449768105204500959772034544288, 1.0449768105204500959772034544289),    -- ν
   (0.4912672934298104564836742050347, 0.4912672934298104564836742050348),    -- R₁ 0 0
   (0.0140774735758421525739499121774, 0.0140774735758421525739499121775),    -- R₁ 0 1
   (-0.8708950976689844577263864252471, -0.870895097668984457726386425247),   -- R₁ 0 2
   (-0.0186780768603258961428107695154, -0.0186780768603258961428107695153),  -- R₁ 1 0
   (0.9998097257793847275982675475877, 0.9998097257793847275982675475878),    -- R₁ 1 1
   (0.0056250939326621353856294248865, 0.0056250939326621353856294248866),    -- R₁ 1 2
   (0.8708085758942365113997289714257, 0.8708085758942365113997289714258),    -- R₁ 2 0
   (0.0135032208999549441672232597195, 0.0135032208999549441672232597196),    -- R₁ 2 1
   (0.4914367580618881115261407398458, 0.4914367580618881115261407398459),    -- R₁ 2 2
   (0.9990137650390564368481102112122, 0.9990137650390564368481102112123),    -- R₂ 0 0
   (0, 0),                                                                    -- R₂ 0 1
   (0.0444015457218432763002531637665, 0.0444015457218432763002531637666),    -- R₂ 0 2
   (0.0198578305541296779811249862155, 0.0198578305541296779811249862156),    -- R₂ 1 0
   (0.8944175554214853104547267159894, 0.8944175554214853104547267159895),    -- R₂ 1 1
   (-0.4467917894495575071276829344883, -0.4467917894495575071276829344882),  -- R₂ 1 2
   (-0.0397135219814663725649027367709, -0.0397135219814663725649027367708),  -- R₂ 2 0
   (0.4472328661378256233886543297909, 0.447232866137825623388654329791),     -- R₂ 2 1
   (0.8935354495586469646587307544798, 0.8935354495586469646587307544799),    -- R₂ 2 2
   (0, 0),                                                                    -- t 0
   (0, 0)]                                                                    -- t 1

/-- **The enclosure of the optimum of the right kite pentagonal trapezohedron.** At the root of
`system`, the Nieuwland number and the entries of the optimal pose lie in the intervals of
`enclosure`, and no interval is wider than `2 ^ -100` (`PolynomialSystem.EnclosedBy`,
`Definitions/Optimum.lean`). -/
theorem enclosedBy : system.EnclosedBy layout enclosure (1 / 2 ^ 100) :=
  Proof.enclosedBy

/-- **The polyhedron is full-dimensional**: its hull has an interior point (its points do not
lie in a plane). -/
theorem interior_nonempty : (interior polyhedron.hull).Nonempty :=
  Proof.fullDim

@[inherit_doc] local notation "θ" => theta

/-- **`θ` is a root of its polynomial**, and it lies between these two rationals, which are at most
`2 ^ -100` apart. -/
theorem theta_isRoot :
    polyEval [-4, 0, -2, 0, 1] θ = 0 ∧
      (1.7989074399478672722612275836242 : ℝ) ≤ θ ∧
      θ ≤ (1.7989074399478672722612275836243 : ℝ) :=
  Proof.theta_isRoot

end Nieuwland.Other.RightKitePentagonalTrapezohedron
