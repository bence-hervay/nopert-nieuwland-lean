import HigherDimensions.Polytopes.cell24.Proof.Geometry.Vertices
import HigherDimensions.Modules.NoFit.Criterion

/-!
# The view-free criterion (owner: geometry)

The generic criterion (`Modules/NoFit/Criterion.lean`; notes/cell24.md section 4, V1 and V5) for
the 24-cell, which is centrally symmetric (`Geometry/Vertices.lean`). With plug `Φ P` and hole `P`,
a fit needs `h(z) < h(Φ z)` for every `z ≠ 0` with `Φ z` on the view's screen (translation 0 by
central symmetry). An antipodal chain is a path in `A_Φ = {z ≠ 0 | h(Φ z) ≤ h(z)}` from `y₀` to
`-y₀` (each step is a segment inside one facet `F` of `Q`, and `F ∩ Φ⁻¹ Q` is convex), so it meets
every screen. A reflection fixes its mirror `m^⊥` pointwise, which every screen meets outside 0.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

/-- **The loop criterion.** An antipodal chain for `Φ` excludes every view and translation
(`Polytope.not_fitsWith_of_hasAntipodalChain`). -/
theorem not_fitsWith_of_hasAntipodalChain {Φ : M4} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (h : HasAntipodalChain Φ) : ¬ FitsWith Φ :=
  Polytope.not_fitsWith_of_hasAntipodalChain isCentrallySymmetric hΦ h

/-- A reflection does not fit (`Polytope.not_fitsWith_of_isReflection`). -/
theorem not_fitsWith_of_isReflection {Φ : M4} (h : IsReflection Φ) : ¬ FitsWith Φ :=
  Polytope.not_fitsWith_of_isReflection (n := 3) (by norm_num) isCentrallySymmetric
    vertices_nonempty h

end Nieuwland.HigherDimensions.cell24.Proof
