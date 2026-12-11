import HigherDimensions.Polytopes.Hypercube.Proof.Nieuwland
import HigherDimensions.Polytopes.Hypercube.Proof.Rupert
import HigherDimensions.Polytopes.Hypercube.Proof.Upper
import HigherDimensions.Polytopes.Hypercube.Proof.Asymptotics
import HigherDimensions.Polytopes.Hypercube.Proof.Digits

/-!
# The hypercube: the result

The `d`-dimensional hypercube is Rupert for every `d ≥ 2`. Its copy scaled by `1 + 27 / 9ᵈ` fits
through it, so its Nieuwland number is at least `1 + 27 / 9ᵈ`.

The staircase rotations (`Hypercube.staircase`) reach that scale through their screen lengths, and
no choice of their angles reaches `1 + 81 / 9ᵈ` that way: for `d = n + 1`, some turns give every
axis screen length below `1 / (1 + 27 / 9ᵈ)`, and every choice of turns leaves some axis above
`1 / (1 + 81 / 9ᵈ)`.

The staircase's best scale `staircaseScale n` in `ℝᵈ`, `d = n + 1` (`Hypercube.Limit`), has
`(staircaseScale n - 1) 9ᵈ → C = 9 / 2 (h / γ) ^ 2`, with `γ = lim x k / 3ᵏ` and `h = lim 3ᵏ a k`
for two explicit sequences, and `C = 49.69147 08326 …` to 100 decimals.
-/

open Filter Topology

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

/-- **The staircase's best scale tends to `1 + C / 9ᵈ`**: in `ℝᵈ`, `d = n + 1`,
`(staircaseScale n - 1) 9ᵈ → C`. -/
theorem tendsto_staircaseScale :
    Tendsto (fun n => (staircaseScale n - 1) * 9 ^ (n + 1)) atTop (𝓝 Limit.C) :=
  Proof.tendsto_staircaseScale

namespace Limit

/-- **`a (k + 1)` is the unique root** in `(0, a k)` of `y (3 - y ^ 2) / (1 + y ^ 2) = a k`. -/
theorem a_succ (k : ℕ) :
    0 < a (k + 1) ∧ a (k + 1) < a k ∧ a (k + 1) * (3 - a (k + 1) ^ 2) / (1 + a (k + 1) ^ 2) = a k ∧
      ∀ y, 0 < y → y < a k → y * (3 - y ^ 2) / (1 + y ^ 2) = a k → y = a (k + 1) := by
  obtain ⟨h0, h1, h2, -, h4⟩ := Proof.a_succ_spec k (Proof.a_bounds k).1 (Proof.a_bounds k).2
  exact ⟨h0, h1, h2, h4⟩

/-- **A check**: `a 1 = √2 - 1`. -/
theorem a_one : a 1 = √2 - 1 :=
  Proof.a_one

/-- **`γ = lim x k / 3ᵏ`**. -/
theorem tendsto_x : Tendsto (fun k => x k / 3 ^ k) atTop (𝓝 γ) :=
  Proof.tendsto_x

/-- **`h = lim 3ᵏ a k`**. -/
theorem tendsto_a : Tendsto (fun k => 3 ^ k * a k) atTop (𝓝 h) :=
  Proof.tendsto_a

/-- **The first 100 decimals of `C`**:
`C = 49.69147 08326 64122 88965 37071 64613 01922 00283 97836 32278`
`11518 24745 96811 79643 58012 40423 22058 28647 49206 94291 …`,
that is, `N < 10¹⁰⁰ C < N + 1` for the integer `N` made of `49` and these 100 digits. -/
theorem C_digits :
    let N : ℕ := 49 * 10 ^ 100 + 6914708326_6412288965_3707164613_0192200283_9783632278 * 10 ^ 50
      + 1151824745_9681179643_5801240423_2205828647_4920694291
    (N : ℝ) < 10 ^ 100 * C ∧ 10 ^ 100 * C < N + 1 :=
  Proof.Digits.check_sound (by decide +kernel)

end Limit

end Nieuwland.HigherDimensions.Hypercube
