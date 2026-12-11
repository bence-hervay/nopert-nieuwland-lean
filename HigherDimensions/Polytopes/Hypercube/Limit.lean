import HigherDimensions.Polytopes.Hypercube.Staircase
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The staircase's best scale and its limit constant

`staircaseScale n` is the best scale of the staircase of `ℝⁿ⁺¹` (`Hypercube.staircase`): the
supremum of the scales `μ > 0` for which some turns give every axis screen length below `1 / μ`,
the test of `exists_staircase_mul_screenLength_lt`.

`(staircaseScale n - 1) 9ⁿ⁺¹` tends to the constant `Limit.C = 9 / 2 (h / γ) ^ 2`, made of two
sequences:

* `x 0 = 0`, `x (k + 1) = 2 x k + √(1 + x k ^ 2)`, and `γ` the supremum of the `x k / 3ᵏ`;
* `a 0 = 1`, `a (k + 1)` the root in `(0, a k)` of `y (3 - y ^ 2) / (1 + y ^ 2) = a k`, and `h` the
  supremum of the `3ᵏ a k`.

Both `x k / 3ᵏ` and `3ᵏ a k` increase to their suprema, and the root is unique (`Hypercube.Result`).
-/

namespace Nieuwland.HigherDimensions.Hypercube

/-- The **best scale of the staircase** of `ℝⁿ⁺¹`: the supremum of the scales `μ > 0` such that
some turns `c i ^ 2 + s i ^ 2 = 1` give every axis of `staircase c s n` screen length below
`1 / μ`. -/
noncomputable def staircaseScale (n : ℕ) : ℝ :=
  sSup {μ : ℝ | 0 < μ ∧ ∃ c s : ℕ → ℝ, (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
    ∀ k, μ * screenLength (staircase c s n) k < 1}

namespace Limit

/-- `x 0 = 0` and `x (k + 1) = 2 x k + √(1 + x k ^ 2)`. -/
noncomputable def x : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * x k + √(1 + x k ^ 2)

/-- `a 0 = 1`, and `a (k + 1)` is the root in `(0, a k)` of `y (3 - y ^ 2) / (1 + y ^ 2) = a k`:
the infimum of those roots, of which there is exactly one. -/
noncomputable def a : ℕ → ℝ
  | 0 => 1
  | k + 1 => sInf {y : ℝ | 0 < y ∧ y < a k ∧ y * (3 - y ^ 2) / (1 + y ^ 2) = a k}

/-- `γ`, the supremum of the `x k / 3ᵏ`. -/
noncomputable def γ : ℝ :=
  ⨆ k, x k / 3 ^ k

/-- `h`, the supremum of the `3ᵏ a k`. -/
noncomputable def h : ℝ :=
  ⨆ k, 3 ^ k * a k

/-- The limit constant `C = 9 / 2 (h / γ) ^ 2`. -/
noncomputable def C : ℝ :=
  9 / 2 * (h / γ) ^ 2

end Limit

end Nieuwland.HigherDimensions.Hypercube
