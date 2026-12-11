import HigherDimensions.Modules.Staircase

/-!
# The staircase rotations of the hypercube

`staircase c s n` is the orthogonal matrix of `ℝⁿ⁺¹` built from the identity of `ℝ¹` by the `n`
steps `tiltUp (c i) (s i)`, `i = 0, …, n - 1`, of `Modules.Staircase`. With `c i ^ 2 + s i ^ 2 = 1`,
step `i` turns the plane of the view direction and the new axis by an angle `φᵢ` with
`c i = sin φᵢ` and `s i = cos φᵢ`. Every angle is free. These are the rotations of the hypercube's
Rupert proof (`Hypercube.Proof.isRupert`), there with one choice of angles.

The screen length `screenLength R k` of axis `k` is the `ℓ₁` length of the shadow of the turned
axis `R eₖ`. The hypercube scaled by `λ ≥ 0` fits through the hypercube when a rotation `R` has
`λ * screenLength R k < 1` for every axis `k` (`Hypercube.Proof.fitsThrough_smul_of_screenLength`).
A staircase is orthogonal; negating its last row, if needed, makes it a rotation with the same
screen lengths.
-/

namespace Nieuwland.HigherDimensions.Hypercube

/-- The **staircase** with turns `(c i, s i)`: the identity of `ℝ¹` followed by the steps
`tiltUp (c i) (s i)` for `i = 0, …, n - 1`, a matrix of `ℝⁿ⁺¹`. -/
def staircase (c s : ℕ → ℝ) : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  | 0 => 1
  | n + 1 => tiltUp (c n) (s n) (staircase c s n)

end Nieuwland.HigherDimensions.Hypercube
