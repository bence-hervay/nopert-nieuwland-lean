import HigherDimensions.Definitions.Polytopes
import Mathlib.Analysis.Real.Sqrt

/-!
# The regular simplex

The polytope `Simplex.polytope d`: the convex hull of the `d + 1` points of `ℝᵈ` made of the unit
vectors `e₀, …, e_{d-1}` and the point `c (1, …, 1)`, `c = (1 - √(d + 1)) / d`. Any two of these
points are `√2` apart: `|eᵢ - eⱼ|² = 2`, and `|eᵢ - c (1, …, 1)|² = 1 - 2c + d c² = 2` because
`d c² - 2c - 1 = 0`. So it is the regular `d`-simplex; for `d = 3` it is a regular tetrahedron
(`c = -1/3`).
-/

namespace Nieuwland.HigherDimensions.Simplex

open Classical in
/-- The regular `d`-simplex: the convex hull of the `d` unit vectors `eᵢ` and the point
`c (1, …, 1)` with `c = (1 - √(d + 1)) / d`. -/
noncomputable def polytope (d : ℕ) : Polytope d where
  vertices :=
    insert (fun _ => (1 - √(d + 1)) / d) (Finset.univ.image fun i : Fin d => Pi.single i 1)

end Nieuwland.HigherDimensions.Simplex
