import HigherDimensions.Polytopes.cell24.Definition
import HigherDimensions.Modules.NoFit.Basic
import HigherDimensions.Modules.Pose.Quaternion

/-!
# The 24-cell's Nopert proof: its names for the shared definitions (transitional)

The definitions are generic (`Modules/NoFit/Basic.lean`: `Polytope.polar`, `FitsWith`,
`HasAntipodalChain`, `IsSymmetry`, `IsReflection`; `Modules/Pose/Quaternion.lean`: `Pose.phi`). This
file gives the 24-cell's short names for them while the proof's files move to the generic statements
in `Modules/` (Bence, 2026-12-10: what is reusable for other solids goes to `Modules/`, the
24-cell's own data and instances stay here). It is deleted when nothing imports it.

Conventions follow the Rust solver `code/nopert4` (notes/cell24/solver-plan.md): `P = polytope`
(vertices `±eᵢ ± eⱼ`), its polar `Q` (vertices `±eᵢ` and `(±½, ±½, ±½, ±½)`), `h(x) = max_p p ⬝ᵥ x`.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

export Nieuwland.HigherDimensions.Pose (toQuat ofQuat pureQuat phiMap phi)

/-- Points of `ℝ⁴`. -/
abbrev V4 := Fin 4 → ℝ

/-- Real `4 × 4` matrices. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The polar `Q` of the 24-cell. -/
abbrev Q : Set V4 := polytope.polar

/-- `polytope.FitsWith Φ`. -/
abbrev FitsWith (Φ : M4) : Prop := polytope.FitsWith Φ

/-- `polytope.HasAntipodalChain Φ`. -/
abbrev HasAntipodalChain (Φ : M4) : Prop := polytope.HasAntipodalChain Φ

/-- `polytope.IsSymmetry g`. -/
abbrev IsSymmetry (g : M4) : Prop := polytope.IsSymmetry g

end Nieuwland.HigherDimensions.cell24.Proof
