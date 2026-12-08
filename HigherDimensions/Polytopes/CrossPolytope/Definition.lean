import HigherDimensions.Definitions.Polytopes

/-!
# The cross-polytope

The polytope `CrossPolytope.polytope d`: the convex hull of the `2d` points `±eᵢ` of `ℝᵈ`, the
unit vectors and their negatives. It is the hypercube's dual. For `d = 3` these are the points of
lean-new's `Platonic.Octahedron.polyhedron`.
-/

namespace Nieuwland.HigherDimensions.CrossPolytope

open Classical in
/-- The `d`-dimensional cross-polytope: the convex hull of the `2d` points `eᵢ` and `-eᵢ`. -/
noncomputable def polytope (d : ℕ) : Polytope d where
  vertices := Finset.univ.biUnion fun i : Fin d => {Pi.single i 1, Pi.single i (-1)}

end Nieuwland.HigherDimensions.CrossPolytope
