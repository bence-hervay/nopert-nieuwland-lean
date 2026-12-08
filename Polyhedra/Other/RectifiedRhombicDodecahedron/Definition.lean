import Definitions.Polyhedra

/-!
# The rectified rhombic dodecahedron

The polyhedron `Other.RectifiedRhombicDodecahedron.polyhedron`: the convex hull of 24 points.
-/

namespace Nieuwland.Other.RectifiedRhombicDodecahedron

open Classical in
/-- The rectified rhombic dodecahedron: the convex hull of these 24 points. -/
noncomputable def polyhedron : Polyhedron where
  vertices := [
    ![1, 1, 3],
    ![1, -1, 3],
    ![-1, 1, 3],
    ![-1, -1, 3],
    ![1, 1, -3],
    ![1, -1, -3],
    ![-1, 1, -3],
    ![-1, -1, -3],
    ![3, 1, 1],
    ![3, 1, -1],
    ![3, -1, 1],
    ![3, -1, -1],
    ![-3, 1, 1],
    ![-3, 1, -1],
    ![-3, -1, 1],
    ![-3, -1, -1],
    ![1, 3, 1],
    ![1, 3, -1],
    ![-1, 3, 1],
    ![-1, 3, -1],
    ![1, -3, 1],
    ![1, -3, -1],
    ![-1, -3, 1],
    ![-1, -3, -1]].toFinset

end Nieuwland.Other.RectifiedRhombicDodecahedron
