import Polyhedra.Other.RectifiedRhombicDodecahedron.Proof.Optimum
import Polyhedra.Other.RectifiedRhombicDodecahedron.Proof.Enclosure

/-!
# The rectified rhombic dodecahedron: the result

The rectified rhombic dodecahedron is Rupert, and its Nieuwland number and an optimal pose are the
one root of the polynomial system `system` (`Polynomials.lean`); `enclosure` holds them to within
`2 ^ -100`. -/

namespace Nieuwland.Other.RectifiedRhombicDodecahedron

open Notation

/-- **The rectified rhombic dodecahedron is Rupert.** -/
theorem isRupert : polyhedron.IsRupert :=
  Proof.isRupert

/-- **The optimum of the rectified rhombic dodecahedron.** The system `system` has exactly one root
in its box; at the root the first variable is the Nieuwland number `ν polyhedron`, which is greater
than `1`, and the variables of `layout` are rotations `R₁`, `R₂` and a translation `t` with which
the polyhedron scaled by `ν polyhedron` fits weakly through itself; no larger copy fits through it
(`Polyhedron.IsOptimum`, `Definitions/Optimum.lean`). -/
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
  [(1.0075915542482721352883556239302, 1.0075915542482721352883556239303),    -- ν
   (-0.0330877058857049004349640739714, -0.0330877058857049004349640739713),  -- R₁ 0 0
   (-0.0000000000000000000000000000001, 0.0000000000000000000000000000001),   -- R₁ 0 1
   (0.9994524519551798514614205267366, 0.9994524519551798514614205267367),    -- R₁ 0 2
   (0.9994524519551798514614205267366, 0.9994524519551798514614205267367),    -- R₁ 1 0
   (-0.0000000000000000000000000000001, 0.0000000000000000000000000000001),   -- R₁ 1 1
   (0.0330877058857049004349640739713, 0.0330877058857049004349640739714),    -- R₁ 1 2
   (-0.0000000000000000000000000000001, 0.0000000000000000000000000000001),   -- R₁ 2 0
   (0.9999999999999999999999999999999, 1.0000000000000000000000000000001),    -- R₁ 2 1
   (-0.0000000000000000000000000000001, 0.0000000000000000000000000000001),   -- R₁ 2 2
   (0, 0),                                                                    -- R₂ 0 0
   (0.283122317618686218684593858791, 0.2831223176186862186845938587911),     -- R₂ 0 1
   (0.9590838093025154176415723299365, 0.9590838093025154176415723299366),    -- R₂ 0 2
   (0.9032962403364202663169959068463, 0.9032962403364202663169959068464),    -- R₂ 1 0
   (-0.4114636117243012983043002038888, -0.4114636117243012983043002038887),  -- R₂ 1 1
   (0.1214643915758091623668522871059, 0.121464391575809162366852287106),     -- R₂ 1 2
   (0.4290173681730007497144148759846, 0.4290173681730007497144148759847),    -- R₂ 2 0
   (0.8663367991104944298435331064633, 0.8663367991104944298435331064634),    -- R₂ 2 1
   (-0.2557433250602931005711748986555, -0.2557433250602931005711748986554),  -- R₂ 2 2
   (0, 0),                                                                    -- t 0
   (0, 0)]                                                                    -- t 1

/-- **The enclosure of the optimum of the rectified rhombic dodecahedron.** At the root of `system`,
the Nieuwland number and the entries of the optimal pose lie in the intervals of `enclosure`, and no
interval is wider than `2 ^ -100` (`PolynomialSystem.EnclosedBy`, `Definitions/Optimum.lean`). -/
theorem enclosedBy : system.EnclosedBy layout enclosure (1 / 2 ^ 100) :=
  Proof.enclosedBy

/-- **The polyhedron is full-dimensional**: its hull has an interior point (its points do not
lie in a plane). -/
theorem interior_nonempty : (interior polyhedron.hull).Nonempty :=
  Proof.fullDim

end Nieuwland.Other.RectifiedRhombicDodecahedron
