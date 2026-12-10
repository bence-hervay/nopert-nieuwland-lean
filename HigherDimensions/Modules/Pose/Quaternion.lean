import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Improper maps of `ℝ⁴` by quaternions

`ℝ⁴` is the quaternions in the basis `1, i, j, k`. Every improper orthogonal map of `ℝ⁴` whose
rotation part turns by less than a half turn is
`Φ(m, w) x = -(1 + w) m x̄ (1 - w) m / (|m|² (1 + |w|²))`: the reflection in `m^⊥` followed by
the rotation about `m` with Cayley vector `w` (a pure quaternion). This is the Rust solver's
`phi_num / phi_den` (`code/nopert4/src/chart.rs`).
-/

namespace Nieuwland.HigherDimensions.Pose

/-- The quaternion with coordinates `x` in the basis `1, i, j, k`. -/
def toQuat (x : Fin 4 → ℝ) : Quaternion ℝ := ⟨x 0, x 1, x 2, x 3⟩

/-- The coordinates of a quaternion in the basis `1, i, j, k`. -/
def ofQuat (q : Quaternion ℝ) : Fin 4 → ℝ := ![q.re, q.imI, q.imJ, q.imK]

/-- The pure quaternion `w₀ i + w₁ j + w₂ k`. -/
def pureQuat (w : Fin 3 → ℝ) : Quaternion ℝ := ⟨0, w 0, w 1, w 2⟩

/-- `Φ(m, w) x = -(1 + w) m x̄ (1 - w) m / (|m|² (1 + |w|²))`. -/
noncomputable def phiMap (m : Fin 4 → ℝ) (w : Fin 3 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (Quaternion.normSq (toQuat m) * (1 + Quaternion.normSq (pureQuat w)))⁻¹ •
    ofQuat (-((1 + pureQuat w) * toQuat m * star (toQuat x) * (1 - pureQuat w) * toQuat m))

/-- The matrix of `Φ(m, w)`: column `j` is `Φ(m, w) eⱼ`. -/
noncomputable def phi (m : Fin 4 → ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => phiMap m w (Pi.single j 1) i

end Nieuwland.HigherDimensions.Pose
