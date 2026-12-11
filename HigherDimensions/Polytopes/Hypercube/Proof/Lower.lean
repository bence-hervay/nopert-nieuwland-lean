import HigherDimensions.Polytopes.Hypercube.Proof.Lengths
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The staircase scales the hypercube by `1 + 27 / 9ᵈ`

Turns for which every axis of `staircase c s n` has screen length below `1 / (1 + 27 / 9ⁿ⁺¹)`
(`exists_mul_screenLength_lt`): with `x = 27 / 9ⁿ⁺¹` and `m = 1 - x`, every step but the first
gives its new axis screen length exactly `m`, and the first turns by `45°`.

* For a tail `t` and `q = 1 - m ^ 2`, the turn `turnSin m t = (m t + √(t ^ 2 + q)) / (1 + t ^ 2)`,
  `turnCos m t = (m - t √(t ^ 2 + q)) / (1 + t ^ 2)` has `turnSin ^ 2 + turnCos ^ 2 = 1` and
  `turnCos + turnSin t = m` (`turn_sq`, `turn_length`), and the next tail is
  `(2 m t + (1 - t ^ 2) √(t ^ 2 + q)) / (1 + t ^ 2) ≤ 3 t + √q` (`turn_tail_le`).
* The steps `n - 1, …, 1` take the tails `orbit m 0 = 0, orbit m 1, …`, so
  `orbit m j ≤ √q (3 ^ j - 1) / 2` (`orbit_le`), and `tail c s n 1 = orbit m (n - 1)`.
* The first two axes get `(1 + T) / √2` with `T = orbit m (n - 1)`. With `u = 1 / 3ⁿ⁻¹`,
  `x = u ^ 2 / 3` and `q ≤ 2 x`, so `6 T ^ 2 ≤ (1 - u) ^ 2`, and `(1 + x) (1 + T) < √2`.
-/

open Finset

namespace Nieuwland.HigherDimensions.Hypercube.Proof

/-- The sine of the turn that gives the new axis screen length `m` above the tail `t`. -/
noncomputable def turnSin (m t : ℝ) : ℝ :=
  (m * t + √(t ^ 2 + (1 - m ^ 2))) / (1 + t ^ 2)

/-- The cosine of the turn that gives the new axis screen length `m` above the tail `t`. -/
noncomputable def turnCos (m t : ℝ) : ℝ :=
  (m - t * √(t ^ 2 + (1 - m ^ 2))) / (1 + t ^ 2)

/-- The tails of the steps `turnSin`, `turnCos`, from the last step down. -/
noncomputable def orbit (m : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => turnSin m (orbit m j) + turnCos m (orbit m j) * orbit m j

/-- The turn is a rotation: `turnSin m t ^ 2 + turnCos m t ^ 2 = 1` for `m ^ 2 ≤ 1`. -/
lemma turn_sq {m : ℝ} (hm : m ^ 2 ≤ 1) (t : ℝ) : turnSin m t ^ 2 + turnCos m t ^ 2 = 1 := by
  have hw := Real.sq_sqrt (show 0 ≤ t ^ 2 + (1 - m ^ 2) by nlinarith [sq_nonneg t])
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [turnSin, turnCos, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
  linear_combination (1 + t ^ 2) * hw

/-- The turn gives the new axis screen length `turnCos m t + turnSin m t * t = m`. -/
lemma turn_length (m t : ℝ) : turnCos m t + turnSin m t * t = m := by
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [turnSin, turnCos]
  field_simp
  ring

/-- The next tail in closed form. -/
lemma turn_tail (m t : ℝ) : turnSin m t + turnCos m t * t =
    (2 * m * t + (1 - t ^ 2) * √(t ^ 2 + (1 - m ^ 2))) / (1 + t ^ 2) := by
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [turnSin, turnCos]
  field_simp
  ring

/-- `turnSin m t ≥ 0` for `m, t ≥ 0`. -/
lemma turnSin_nonneg {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) : 0 ≤ turnSin m t :=
  div_nonneg (by positivity) (by positivity)

/-- `turnCos m t ≥ 0` when `t √(t ^ 2 + 1 - m ^ 2) ≤ m`. -/
lemma turnCos_nonneg {m t : ℝ} (h : t * √(t ^ 2 + (1 - m ^ 2)) ≤ m) : 0 ≤ turnCos m t :=
  div_nonneg (by linarith) (by positivity)

/-- The next tail is at most `3 t + √(1 - m ^ 2)`. -/
lemma turn_tail_le {m t : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (ht : 0 ≤ t) :
    turnSin m t + turnCos m t * t ≤ 3 * t + √(1 - m ^ 2) := by
  have hq : 0 ≤ 1 - m ^ 2 := by nlinarith
  have hσ := Real.sq_sqrt hq
  have hw : √(t ^ 2 + (1 - m ^ 2)) ≤ t + √(1 - m ^ 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sqrt_nonneg (1 - m ^ 2)]
  have hw0 := Real.sqrt_nonneg (t ^ 2 + (1 - m ^ 2))
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [turn_tail, div_le_iff₀ hD]
  nlinarith [mul_nonneg (sq_nonneg t) hw0, mul_nonneg ht (sub_nonneg.2 hm1),
    mul_nonneg (sq_nonneg t) ht]

/-- **The tails grow at most threefold**: `0 ≤ orbit m j ≤ √(1 - m ^ 2) (3 ^ j - 1) / 2` while the
bound stays below `1 / 2`. -/
lemma orbit_le {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (j : ℕ)
    (hj : √(1 - m ^ 2) * (3 ^ j - 1) ≤ 1) :
    0 ≤ orbit m j ∧ orbit m j ≤ √(1 - m ^ 2) * (3 ^ j - 1) / 2 := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    have hσ := Real.sqrt_nonneg (1 - m ^ 2)
    have h3 : (3 : ℝ) ^ j ≤ 3 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨h0, h1⟩ := ih (le_trans (by nlinarith) hj)
    have ht1 : orbit m j ≤ 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [orbit, turn_tail]
      have : 0 ≤ 1 - orbit m j ^ 2 := by nlinarith
      positivity
    · rw [orbit]
      refine (turn_tail_le hm0 hm1 h0).trans ?_
      rw [show (3 : ℝ) ^ (j + 1) = 3 * 3 ^ j by ring]
      nlinarith

/-- The turns of the lower bound: `45°` for step `0`, and for step `i ≥ 1` the turn that gives
axis `i + 1` screen length `m` above the tail `orbit m (n - 1 - i)`. -/
noncomputable def lowSin (m : ℝ) (n i : ℕ) : ℝ :=
  if i = 0 then √2 / 2 else turnSin m (orbit m (n - 1 - i))

/-- The cosines of `lowSin`. -/
noncomputable def lowCos (m : ℝ) (n i : ℕ) : ℝ :=
  if i = 0 then √2 / 2 else turnCos m (orbit m (n - 1 - i))

/-- The tails of the lower-bound turns, when they are nonnegative: `tail (n - j) = orbit m j` for
`j ≤ n - 1`. -/
lemma tail_low {m : ℝ} {n : ℕ}
    (hpos : ∀ i, 1 ≤ i → i < n → 0 ≤ lowSin m n i ∧ 0 ≤ lowCos m n i) :
    ∀ j, j ≤ n - 1 → tail (lowSin m n) (lowCos m n) n (n - j) = orbit m j := by
  intro j
  induction j with
  | zero => exact fun _ => by simp [orbit]
  | succ j ih =>
    intro hj
    have hk : n - (j + 1) < n := by omega
    rw [tail_eq _ _ hk, show n - (j + 1) + 1 = n - j by omega, ih (by omega)]
    obtain ⟨h₁, h₂⟩ := hpos (n - (j + 1)) (by omega) hk
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂, lowSin, lowCos, ite_eq_right (by omega),
      ite_eq_right (by omega), show n - 1 - (n - (j + 1)) = j by omega, orbit]

/-- The turns stay in the first quadrant: `turnSin m t ≥ 0` and `turnCos m t ≥ 0` for
`2 / 3 ≤ m ≤ 1` and `t ^ 2 ≤ 1 / 6`, since then `t ^ 2 (t ^ 2 + 1 - m ^ 2) ≤ 5 / 36 < m ^ 2`. -/
lemma turn_nonneg {m t : ℝ} (hm : 2 / 3 ≤ m) (hm1 : m ≤ 1) (ht : 0 ≤ t) (ht6 : t ^ 2 ≤ 1 / 6) :
    0 ≤ turnSin m t ∧ 0 ≤ turnCos m t := by
  refine ⟨turnSin_nonneg (by linarith) ht, turnCos_nonneg ?_⟩
  have hw := Real.sq_sqrt (show 0 ≤ t ^ 2 + (1 - m ^ 2) by nlinarith)
  have hw0 := Real.sqrt_nonneg (t ^ 2 + (1 - m ^ 2))
  rw [← sq_le_sq₀ (mul_nonneg ht hw0) (by linarith), mul_pow, hw]
  nlinarith

/-- **The tails of the lower bound stay small**: for `u 3ⁿ = 1` and `m = 1 - u ^ 2 / 3`,
`0 ≤ orbit m j` and `orbit m j ^ 2 ≤ 1 / 6` for `j ≤ n`, and `6 (orbit m n) ^ 2 ≤ (1 - u) ^ 2`.

Proof steps:
* `σ = √(1 - m ^ 2)` has `σ ^ 2 = x (2 - x) ≤ 2 x` with `x = u ^ 2 / 3`.
* With `K = 3ⁿ`, `1 - u = u (K - 1)`, so `(σ (K - 1)) ^ 2 ≤ 2 / 3 (1 - u) ^ 2 ≤ 2 / 3`.
* `orbit_le` bounds `orbit m j` by `σ (3 ^ j - 1) / 2 ≤ σ (K - 1) / 2`. -/
lemma orbit_low {u m : ℝ} {n : ℕ} (huK : u * 3 ^ n = 1) (hm : m = 1 - u ^ 2 / 3) :
    (∀ j ≤ n, 0 ≤ orbit m j ∧ orbit m j ^ 2 ≤ 1 / 6) ∧ 6 * orbit m n ^ 2 ≤ (1 - u) ^ 2 := by
  have hK1 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have hu0 : 0 < u := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have hm0 : 0 ≤ m := by nlinarith
  have hm1 : m ≤ 1 := by nlinarith
  have hσ0 : 0 ≤ √(1 - m ^ 2) := Real.sqrt_nonneg _
  have hσ2 : √(1 - m ^ 2) ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq : √(1 - m ^ 2) ^ 2 ≤ 2 * (u ^ 2 / 3) := by
    rw [hσ2, hm]
    nlinarith
  have hσK : (√(1 - m ^ 2) * (3 ^ n - 1)) ^ 2 ≤ 2 / 3 * (1 - u) ^ 2 := by
    have h1u : 1 - u = u * (3 ^ n - 1) := by linarith
    rw [h1u, mul_pow, mul_pow]
    have hK0 : 0 ≤ ((3 : ℝ) ^ n - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hσK1 : √(1 - m ^ 2) * (3 ^ n - 1) ≤ 1 := by
    nlinarith [mul_nonneg hσ0 (sub_nonneg.2 hK1)]
  have horb : ∀ j ≤ n, 0 ≤ orbit m j ∧ orbit m j ≤ √(1 - m ^ 2) * (3 ^ n - 1) / 2 := by
    intro j hj
    have h3 : (3 : ℝ) ^ j ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hj
    have h3' : √(1 - m ^ 2) * (3 ^ j - 1) ≤ √(1 - m ^ 2) * (3 ^ n - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hσ0
    obtain ⟨h₀, h₁⟩ := orbit_le hm0 hm1 j (h3'.trans hσK1)
    exact ⟨h₀, h₁.trans (by linarith)⟩
  have hsq : ∀ j ≤ n, orbit m j ^ 2 ≤ (√(1 - m ^ 2) * (3 ^ n - 1)) ^ 2 / 4 := by
    intro j hj
    obtain ⟨h₀, h₁⟩ := horb j hj
    have := pow_le_pow_left₀ h₀ h₁ 2
    linarith [show (√(1 - m ^ 2) * (3 ^ n - 1) / 2) ^ 2 =
      (√(1 - m ^ 2) * (3 ^ n - 1)) ^ 2 / 4 by ring]
  refine ⟨fun j hj => ⟨(horb j hj).1, ?_⟩, ?_⟩
  · nlinarith [hsq j hj, sq_nonneg (1 - u)]
  · nlinarith [hsq n le_rfl]

/-- **The first two axes**: `(1 + u ^ 2 / 3) (1 + T) √2 / 2 < 1` for `0 < u ≤ 1`, `T ≥ 0` and
`6 T ^ 2 ≤ (1 - u) ^ 2`. Then `T ≤ 0.40825 (1 - u)`, and
`(1 + u ^ 2 / 3) (1 + 0.40825 (1 - u)) ≤ 1.40825 < √2`. -/
lemma first_axes_lt {u T : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hT0 : 0 ≤ T)
    (hT6 : 6 * T ^ 2 ≤ (1 - u) ^ 2) : (1 + u ^ 2 / 3) * (√2 / 2 + √2 / 2 * T) < 1 := by
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hTu : T ≤ 40825 / 100000 * (1 - u) := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu1)]
  have hf : -(40825 / 100000) + 140825 / 300000 * u - 40825 / 300000 * u ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (1 - u)]
  have hpoly : (1 + u ^ 2 / 3) * (1 + T) ≤ 140825 / 100000 := by
    have h1 : (1 + u ^ 2 / 3) * (1 + T) ≤ (1 + u ^ 2 / 3) * (1 + 40825 / 100000 * (1 - u)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [mul_nonneg hu0.le (neg_nonneg.2 hf)]
  have hr1 : 140825 / 100000 < √2 := by nlinarith
  have : (1 + u ^ 2 / 3) * (√2 / 2 + √2 / 2 * T) = √2 / 2 * ((1 + u ^ 2 / 3) * (1 + T)) := by
    ring
  rw [this]
  nlinarith

/-- **The staircase scales the hypercube of `ℝⁿ⁺¹` by `1 + 27 / 9ⁿ⁺¹`**: some turns
`c i ^ 2 + s i ^ 2 = 1` give every axis of `staircase c s n` screen length below
`1 / (1 + 27 / 9ⁿ⁺¹)`.

Proof steps:
* With `u = 1 / 3ⁿ⁻¹`: `27 / 9ⁿ⁺¹ = x = u ^ 2 / 3`, and `m = 1 - x`.
* The tails `orbit m j`, `j ≤ n - 1`, are small (`orbit_low`), so the turns `lowSin`, `lowCos` are
  nonnegative (`turn_nonneg`), and `tail 1 = T = orbit m (n - 1)` (`tail_low`).
* Axes `2, …, n` have screen length `m` (`turn_length`), and `(1 + x) m = 1 - x ^ 2 < 1`.
* Axes `0` and `1` have screen length `(1 + T) √2 / 2`, and `first_axes_lt`. -/
theorem exists_mul_screenLength_lt (n : ℕ) (hn : 1 ≤ n) :
    ∃ c s : ℕ → ℝ, (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      ∀ k, (1 + 27 / 9 ^ (n + 1)) * screenLength (staircase c s n) k < 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hK0 : (0 : ℝ) < 3 ^ n := by positivity
  have huK : 1 / 3 ^ n * (3 : ℝ) ^ n = 1 := by field_simp
  have hx : (27 : ℝ) / 9 ^ (n + 1 + 1) = (1 / 3 ^ n) ^ 2 / 3 := by
    have h9 : (9 : ℝ) ^ n = (3 ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [pow_add, pow_add, h9]
    field_simp
    norm_num
  obtain ⟨horb, hT6⟩ := orbit_low huK rfl
  have hu0 : (0 : ℝ) < 1 / 3 ^ n := by positivity
  have hu1 : (1 : ℝ) / 3 ^ n ≤ 1 := by
    rw [div_le_one hK0]
    exact one_le_pow₀ (by norm_num)
  have hx0 : (0 : ℝ) < (1 / 3 ^ n) ^ 2 / 3 := by positivity
  have hx1 : ((1 : ℝ) / 3 ^ n) ^ 2 / 3 ≤ 1 / 3 := by nlinarith
  set m : ℝ := 1 - (1 / 3 ^ n) ^ 2 / 3 with hm_def
  have hpos : ∀ i, 1 ≤ i → i < n + 1 →
      0 ≤ lowSin m (n + 1) i ∧ 0 ≤ lowCos m (n + 1) i := by
    intro i hi1 hin
    obtain ⟨h₀, h₆⟩ := horb (n + 1 - 1 - i) (by omega)
    rw [lowSin, lowCos, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact turn_nonneg (by linarith) (by linarith) h₀ h₆
  have htail := tail_low hpos
  have hT1 : tail (lowSin m (n + 1)) (lowCos m (n + 1)) (n + 1) 1 = orbit m n := by
    have := htail n (by omega)
    rwa [show n + 1 - n = 1 by omega] at this
  have hs0 : |√2 / 2| = √2 / 2 := abs_of_nonneg (by positivity)
  have hfirst := first_axes_lt hu0 hu1 (horb n le_rfl).1 hT6
  have hxm : (1 + (1 / 3 ^ n) ^ 2 / 3) * m < 1 := by nlinarith
  rw [hx]
  refine ⟨lowSin m (n + 1), lowCos m (n + 1), fun i => ?_, fun k => ?_⟩
  · by_cases hi : i = 0
    · rw [lowSin, lowCos, ite_eq_left hi, ite_eq_left hi]
      have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith [show (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = √2 ^ 2 / 2 by ring]
    · rw [lowSin, lowCos, ite_eq_right hi, ite_eq_right hi]
      exact turn_sq (by nlinarith) _
  · induction k using Fin.cases with
    | zero =>
      rw [screenLength_staircase_zero, tail_eq _ _ (by omega : 0 < n + 1), zero_add, hT1, lowSin,
        lowCos, ite_eq_left rfl, ite_eq_left rfl, hs0]
      exact hfirst
    | succ j =>
      have h := screenLength_staircase_succ (lowSin m (n + 1)) (lowCos m (n + 1)) j.isLt
      rw [show (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1 + 1)) = j.succ from rfl] at h
      rw [h]
      by_cases hj : (j : ℕ) = 0
      · rw [hj, zero_add, hT1, lowSin, lowCos, ite_eq_left rfl, ite_eq_left rfl, hs0]
        exact hfirst
      · have hj' := htail (n + 1 - ((j : ℕ) + 1)) (by omega)
        rw [show n + 1 - (n + 1 - ((j : ℕ) + 1)) = (j : ℕ) + 1 by omega] at hj'
        obtain ⟨h₁, h₂⟩ := hpos j (by omega) j.isLt
        rw [hj', abs_of_nonneg h₁, abs_of_nonneg h₂, lowSin, lowCos, ite_eq_right hj,
          ite_eq_right hj, show n + 1 - 1 - (j : ℕ) = n + 1 - ((j : ℕ) + 1) by omega,
          turn_length]
        exact hxm

end Nieuwland.HigherDimensions.Hypercube.Proof
