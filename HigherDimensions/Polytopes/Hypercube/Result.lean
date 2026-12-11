import HigherDimensions.Polytopes.Hypercube.Proof.Nieuwland
import HigherDimensions.Polytopes.Hypercube.Proof.Rupert
import HigherDimensions.Polytopes.Hypercube.Proof.Upper

/-!
# The hypercube: the result

The `d`-dimensional hypercube is Rupert for every `d ≥ 2`. Its copy scaled by `1 + 27 / 9ᵈ` fits
through it, so its Nieuwland number is at least `1 + 27 / 9ᵈ`.

The staircase rotations (`Hypercube.staircase`) reach that scale through their screen lengths, and
no choice of their angles reaches `1 + 81 / 9ᵈ` that way: for `d = n + 1`, some turns give every
axis screen length below `1 / (1 + 27 / 9ᵈ)`, and every choice of turns leaves some axis above
`1 / (1 + 81 / 9ᵈ)`.
-/

namespace Nieuwland.HigherDimensions.Hypercube

/-- **The `d`-dimensional hypercube is Rupert** for every `d ≥ 2`. -/
theorem isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert :=
  Proof.isRupert d hd

/-- **The `d`-dimensional hypercube scaled by `1 + 27 / 9ᵈ` fits through it**, for every
`d ≥ 2`. -/
theorem fitsThrough_smul (d : ℕ) (hd : 2 ≤ d) :
    ((polytope d).smul (1 + 27 / 9 ^ d)).FitsThrough (polytope d) :=
  Proof.fitsThrough_smul d hd

/-- **The Nieuwland number of the `d`-dimensional hypercube is at least `1 + 27 / 9ᵈ`**, for every
`d ≥ 2`. -/
theorem le_nieuwland (d : ℕ) (hd : 2 ≤ d) : 1 + 27 / 9 ^ d ≤ (polytope d).nieuwland :=
  Proof.le_nieuwland d hd

/-- **The staircase reaches the scale `1 + 27 / 9ᵈ`**: in `ℝᵈ`, `d = n + 1 ≥ 2`, some turns
`c i ^ 2 + s i ^ 2 = 1` give every axis of `staircase c s n` screen length below
`1 / (1 + 27 / 9ᵈ)`. -/
theorem exists_staircase_mul_screenLength_lt (n : ℕ) (hn : 1 ≤ n) :
    ∃ c s : ℕ → ℝ, (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      ∀ k, (1 + 27 / 9 ^ (n + 1)) * screenLength (staircase c s n) k < 1 :=
  Proof.exists_mul_screenLength_lt n hn

/-- **The staircase does not reach the scale `1 + 81 / 9ᵈ`**: in `ℝᵈ`, `d = n + 1 ≥ 2`, every
choice of turns `c i ^ 2 + s i ^ 2 = 1` leaves some axis of `staircase c s n` with screen length
above `1 / (1 + 81 / 9ᵈ)`. -/
theorem staircase_exists_lt_mul_screenLength (n : ℕ) (hn : 1 ≤ n) (c s : ℕ → ℝ)
    (hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1) :
    ∃ k, 1 < (1 + 81 / 9 ^ (n + 1)) * screenLength (staircase c s n) k :=
  Proof.exists_lt_mul_screenLength n hn c s hcs

end Nieuwland.HigherDimensions.Hypercube
