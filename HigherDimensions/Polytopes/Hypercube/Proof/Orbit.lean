import HigherDimensions.Polytopes.Hypercube.Limit
import HigherDimensions.Polytopes.Hypercube.Proof.Lower
import HigherDimensions.Polytopes.Hypercube.Proof.Sequences
import HigherDimensions.Polytopes.Hypercube.Proof.Upper

/-!
# The best scale through the tail map `F`

`F m t = turnSin m t + turnCos m t · t` is the tail after the turn that gives its new axis screen
length exactly `m` above the tail `t` (`Proof.Lower`), and `orbit m` iterates it from `0`. With
`q = 1 - m ^ 2` and `w = √(t ^ 2 + q)`, `F m t = (2 m t + (1 - t ^ 2) w) / (1 + t ^ 2)`.

* **No turn does better** (`F_le_of_turn`): a turn `a ^ 2 + b ^ 2 = 1` with `b + a t ≤ m` leaves a
  tail `a + b t ≥ F m t`, when `a, t ≤ 0.4143` and `0.9 ≤ m < 1`.
* So `1 / m ≤ staircaseScale n` when the orbit stays in `[0, 0.4143]` and
  `1 + orbit m (n - 1) ≤ √2 m` (`le_staircaseScale`): the orbit's turns, after a first turn of
  `45°`, give every axis screen length at most `m`.
* And `staircaseScale n ≤ 1 / m` when no sequence `v` has `v 0 = 0`, `0 ≤ v j ≤ √2 m - 1` and
  `F m (v j) ≤ v (j + 1)` (`staircaseScale_le`): the tails of turns with every screen length at most
  `m` would be one.

Bounds on `F` (`0.9 ≤ m ≤ 1`, `0 ≤ t ≤ 0.4143`, `P` of `Proof.Sequences`):
`(2 t + w) (1 - 2 t ^ 2 - q) ≤ F m t ≤ 2 t + w` and `P t ≤ F m t ≤ P t + q / (2 t)`.
-/

open Finset

namespace Nieuwland.HigherDimensions.Hypercube.Proof

/-- The tail map: the tail after the turn that gives its new axis screen length `m` above the
tail `t`. -/
noncomputable def F (m t : ℝ) : ℝ :=
  turnSin m t + turnCos m t * t

lemma orbit_succ (m : ℝ) (j : ℕ) : orbit m (j + 1) = F m (orbit m j) :=
  rfl

/-- `F m t (1 + t ^ 2) = 2 m t + (1 - t ^ 2) √(t ^ 2 + 1 - m ^ 2)`. -/
lemma F_mul (m t : ℝ) :
    F m t * (1 + t ^ 2) = 2 * m * t + (1 - t ^ 2) * √(t ^ 2 + (1 - m ^ 2)) := by
  rw [F, turn_tail, div_mul_cancel₀ _ (by positivity)]

lemma F_zero {m : ℝ} : F m 0 = √(1 - m ^ 2) := by
  have := F_mul m 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one,
    mul_zero, sub_zero, one_mul, zero_add] at this
  exact this

/-- `F m t ≤ 2 t + √(t ^ 2 + q)`. -/
lemma F_le {m t : ℝ} (hm : m ≤ 1) (ht : 0 ≤ t) : F m t ≤ 2 * t + √(t ^ 2 + (1 - m ^ 2)) := by
  have h := F_mul m t
  have hw := Real.sqrt_nonneg (t ^ 2 + (1 - m ^ 2))
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hD
  rw [h]
  nlinarith [mul_nonneg (sq_nonneg t) hw, mul_nonneg ht (sub_nonneg.2 hm), pow_nonneg ht 3]

/-- `(2 t + √(t ^ 2 + q)) (1 - 2 t ^ 2 - q) ≤ F m t`, with `q = 1 - m ^ 2`.

Proof steps:
* `F m t (1 + t ^ 2) = (2 t + w) (1 - t ^ 2) + 2 t (m - 1 + t ^ 2)`, and `1 - m ≤ q`.
* `(1 - 2 t ^ 2 - q) (1 + t ^ 2) = 1 - t ^ 2 - 2 t ^ 4 - q (1 + t ^ 2)`, and `2 t + w ≥ 2 t`. -/
lemma le_F {m t : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1) (ht : 0 ≤ t) :
    (2 * t + √(t ^ 2 + (1 - m ^ 2))) * (1 - 2 * t ^ 2 - (1 - m ^ 2)) ≤ F m t := by
  have h := F_mul m t
  have hw := Real.sqrt_nonneg (t ^ 2 + (1 - m ^ 2))
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hq : 1 - m ≤ 1 - m ^ 2 := by nlinarith
  have hq0 : 0 ≤ 1 - m ^ 2 := by nlinarith
  refine le_of_mul_le_mul_right ?_ hD
  rw [h]
  have e : (2 * t + √(t ^ 2 + (1 - m ^ 2))) * (1 - 2 * t ^ 2 - (1 - m ^ 2)) * (1 + t ^ 2) =
      (2 * t + √(t ^ 2 + (1 - m ^ 2))) * (1 - t ^ 2) -
        (2 * t + √(t ^ 2 + (1 - m ^ 2))) * (2 * t ^ 4 + (1 - m ^ 2) * (1 + t ^ 2)) := by
    ring
  rw [e]
  have h1 : 2 * t * (1 - m ^ 2) ≤
      (2 * t + √(t ^ 2 + (1 - m ^ 2))) * (2 * t ^ 4 + (1 - m ^ 2) * (1 + t ^ 2)) := by
    nlinarith [mul_nonneg hw (show 0 ≤ 2 * t ^ 4 + (1 - m ^ 2) * (1 + t ^ 2) by positivity),
      mul_nonneg ht (pow_nonneg ht 4), mul_nonneg (mul_nonneg ht hq0) (sq_nonneg t)]
  nlinarith [mul_nonneg ht (sub_nonneg.2 hq), pow_nonneg ht 3]

/-- **`P t ≤ F m t`** for `0 ≤ t ≤ 0.4143` and `0.9 ≤ m ≤ 1`.

Proof steps:
* `(F m t - P t) (1 + t ^ 2) = (1 - t ^ 2) (w - t) - 2 t (1 - m)`.
* `(w - t) (w + t) = q = (1 - m) (1 + m)`, so `(1 + m)` times this is
  `(w - t) ((1 - t ^ 2) (1 + m) - 2 t (w + t)) ≥ 0`, as `w ≤ 0.6015`. -/
lemma P_le_F {m t : ℝ} (hm0 : 0.9 ≤ m) (hm : m ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 0.4143) :
    P t ≤ F m t := by
  have h := F_mul m t
  have hq0 : 0 ≤ 1 - m ^ 2 := by nlinarith
  have hw2 := Real.sq_sqrt (show 0 ≤ t ^ 2 + (1 - m ^ 2) by positivity)
  have hw0 := Real.sqrt_nonneg (t ^ 2 + (1 - m ^ 2))
  set w := √(t ^ 2 + (1 - m ^ 2))
  have hwt : t ≤ w := by nlinarith
  have hw1 : w ≤ 0.6015 := by nlinarith
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hP : P t * (1 + t ^ 2) = t * (3 - t ^ 2) := by
    rw [P, div_mul_cancel₀ _ hD.ne']
  refine le_of_mul_le_mul_right ?_ hD
  rw [h, hP]
  have hbr : 0 ≤ (1 - t ^ 2) * (1 + m) - 2 * t * (w + t) := by nlinarith
  have hkey : 2 * t * (1 - m) * (1 + m) ≤ (1 - t ^ 2) * (w - t) * (1 + m) := by
    have e1 : (1 - m) * (1 + m) = (w - t) * (w + t) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hwt) hbr]
  have hkey' : 2 * t * (1 - m) ≤ (1 - t ^ 2) * (w - t) :=
    le_of_mul_le_mul_right hkey (by linarith)
  nlinarith

/-- **`F m t ≤ P t + q / (2 t)`** for `0 < t` and `0 ≤ m ≤ 1`:
`(F m t - P t) (1 + t ^ 2) ≤ (1 - t ^ 2) (w - t) ≤ (1 + t ^ 2) (w - t)`, and
`(w - t) 2 t ≤ (w - t) (w + t) = q`. -/
lemma F_le_P_add {m t : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1) (ht : 0 < t) :
    F m t ≤ P t + (1 - m ^ 2) / (2 * t) := by
  have h := F_mul m t
  have hq0 : 0 ≤ 1 - m ^ 2 := by nlinarith
  have hw2 := Real.sq_sqrt (show 0 ≤ t ^ 2 + (1 - m ^ 2) by positivity)
  have hw0 := Real.sqrt_nonneg (t ^ 2 + (1 - m ^ 2))
  set w := √(t ^ 2 + (1 - m ^ 2))
  have hwt : t ≤ w := by nlinarith
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hP : P t * (1 + t ^ 2) = t * (3 - t ^ 2) := by
    rw [P, div_mul_cancel₀ _ hD.ne']
  have h1 : F m t - P t ≤ w - t := by
    refine le_of_mul_le_mul_right ?_ hD
    rw [sub_mul, sub_mul, h, hP]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 hwt), mul_nonneg ht.le (sub_nonneg.2 hm)]
  have h2 : w - t ≤ (1 - m ^ 2) / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `t ≤ F m t` for `0 ≤ t ≤ 0.4143` and `0.9 ≤ m ≤ 1`: `t ≤ 2 t ≤ P t ≤ F m t`. -/
lemma le_F_self {m t : ℝ} (hm0 : 0.9 ≤ m) (hm : m ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 0.4143) :
    t ≤ F m t := by
  have := two_mul_le_P ht ht'
  have := P_le_F hm0 hm ht ht'
  linarith

/-- **No turn does better than `F`**: if a turn `a ^ 2 + b ^ 2 = 1` (`a, b ≥ 0`) keeps the new
axis at screen length `b + a t ≤ m`, with `0.9 ≤ m < 1` and `a, t ≤ 0.4143`, then its tail is
`a + b t ≥ F m t`.

Proof steps:
* The exact turn `u = turnSin m t`, `v = turnCos m t` has `u ^ 2 + v ^ 2 = 1`, `v + u t = m`,
  `v ≥ 0` and `u - t v = w = √(t ^ 2 + q) > t`.
* `a ≥ u`: otherwise `b > v`, and `(b + v) (b + a t - m) = (u - a) (w + a - t b) > 0`.
* `(v + b) ((a + b t) - (u + v t)) = (a - u) (v + b - t (a + u))`, and
  `v + b - t (a + u) ≥ 0.9 - 2 · 0.4143 ^ 2 > 0`. -/
lemma F_le_of_turn {m t a b : ℝ} (hm0 : 0.9 ≤ m) (hm : m < 1) (ht : 0 ≤ t) (ht' : t ≤ 0.4143)
    (ha : 0 ≤ a) (ha' : a ≤ 0.4143) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (h : b + a * t ≤ m) : F m t ≤ a + b * t := by
  have hq : 0 < 1 - m ^ 2 := by nlinarith
  have hw2 := Real.sq_sqrt (show 0 ≤ t ^ 2 + (1 - m ^ 2) by positivity)
  have hw0 := Real.sqrt_nonneg (t ^ 2 + (1 - m ^ 2))
  have hwt : t < √(t ^ 2 + (1 - m ^ 2)) := by nlinarith
  have hw1 : √(t ^ 2 + (1 - m ^ 2)) ≤ 0.6015 := by nlinarith
  have huv := turn_sq (show m ^ 2 ≤ 1 by nlinarith) t
  have hlen := turn_length m t
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hdiff : turnSin m t - t * turnCos m t = √(t ^ 2 + (1 - m ^ 2)) := by
    rw [turnSin, turnCos]
    field_simp
    ring
  have htw : t * √(t ^ 2 + (1 - m ^ 2)) ≤ m := by
    have := mul_le_mul ht' hw1 hw0 (by norm_num)
    linarith
  have hv : 0 ≤ turnCos m t := turnCos_nonneg htw
  have hu : 0 ≤ turnSin m t := turnSin_nonneg (by linarith) ht
  have hF : F m t = turnSin m t + turnCos m t * t := rfl
  rw [hF]
  set u := turnSin m t
  set v := turnCos m t
  set w := √(t ^ 2 + (1 - m ^ 2))
  have ha2 : a ^ 2 ≤ 0.4143 ^ 2 := pow_le_pow_left₀ ha ha' 2
  have hb9 : 0.9 ≤ b := by
    by_contra hc
    rw [not_le] at hc
    have := pow_lt_pow_left₀ hc hb (by norm_num : (2 : ℕ) ≠ 0)
    nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hau : u ≤ a := by
    by_contra hc
    rw [not_le] at hc
    have hsq : a ^ 2 < u ^ 2 := pow_lt_pow_left₀ hc ha (by norm_num)
    have hbv : v < b := by
      by_contra hbv
      rw [not_lt] at hbv
      have := pow_le_pow_left₀ hb hbv 2
      linarith
    have hkey : (b + v) * (b + a * t - m) = (u - a) * (w + a - t * b) := by
      linear_combination (b + v) * hlen + (u - a) * hdiff + hab - huv
    have htb : t * b ≤ t := mul_le_of_le_one_right ht hb1
    have hpos : 0 < (u - a) * (w + a - t * b) := mul_pos (by linarith) (by linarith)
    have hneg : (b + v) * (b + a * t - m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hkey : (v + b) * ((a + b * t) - (u + v * t)) = (a - u) * (v + b - t * (a + u)) := by
    linear_combination t * hab - t * huv
  have hta : t * (a + u) ≤ 0.4143 * 0.8286 :=
    mul_le_mul ht' (by linarith) (by linarith) (by norm_num)
  have hbr : 0 ≤ v + b - t * (a + u) := by linarith
  have hprod : 0 ≤ (v + b) * ((a + b * t) - (u + v * t)) := by
    rw [hkey]
    exact mul_nonneg (by linarith) hbr
  have := (mul_nonneg_iff_of_pos_left (show 0 < v + b by linarith)).mp hprod
  linarith

/-- The exact turns stay in the first quadrant: `turnSin m t ≥ 0` and `turnCos m t ≥ 0` for
`0.9 ≤ m ≤ 1` and `0 ≤ t ≤ 0.4143`, since then `t √(t ^ 2 + 1 - m ^ 2) ≤ 0.4143 · 0.6015 ≤ m`. -/
lemma turn_nonneg' {m t : ℝ} (hm0 : 0.9 ≤ m) (hm : m ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 0.4143) :
    0 ≤ turnSin m t ∧ 0 ≤ turnCos m t := by
  refine ⟨turnSin_nonneg (by linarith) ht, turnCos_nonneg ?_⟩
  have hw2 := Real.sq_sqrt (show 0 ≤ t ^ 2 + (1 - m ^ 2) by nlinarith)
  have hw0 := Real.sqrt_nonneg (t ^ 2 + (1 - m ^ 2))
  have hw1 : √(t ^ 2 + (1 - m ^ 2)) ≤ 0.6015 := by nlinarith
  have := mul_le_mul ht' hw1 hw0 (by norm_num)
  linarith

/-- Screen lengths are nonnegative. -/
lemma screenLength_nonneg {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin (n + 1)) :
    0 ≤ screenLength R k := by
  rw [screenLength_succ]
  exact sum_nonneg fun _ _ => abs_nonneg _

/-- The scales that the staircase passes are bounded by `1 + 81 / 9ⁿ⁺¹`
(`exists_lt_mul_screenLength`). -/
lemma bddAbove_scales {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {μ : ℝ | 0 < μ ∧ ∃ c s : ℕ → ℝ, (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      ∀ k, μ * screenLength (staircase c s n) k < 1} := by
  refine ⟨1 + 81 / 9 ^ (n + 1), fun μ ⟨_, c, s, hcs, hL⟩ => ?_⟩
  obtain ⟨k, hk⟩ := exists_lt_mul_screenLength n hn c s hcs
  by_contra hc
  rw [not_le] at hc
  have := mul_le_mul_of_nonneg_right hc.le (screenLength_nonneg (staircase c s n) k)
  linarith [hL k]

/-- The scales that the staircase passes include `1 + 27 / 9ⁿ⁺¹` (`exists_mul_screenLength_lt`). -/
lemma nonempty_scales {n : ℕ} (hn : 1 ≤ n) :
    {μ : ℝ | 0 < μ ∧ ∃ c s : ℕ → ℝ, (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      ∀ k, μ * screenLength (staircase c s n) k < 1}.Nonempty :=
  ⟨_, by positivity, exists_mul_screenLength_lt n hn⟩

/-- **The orbit's turns**: if `0.9 ≤ m < 1`, the orbit stays in `[0, 0.4143]` up to step `n`, and
`1 + orbit m n ≤ √2 m`, then the turns `lowSin m (n + 1)`, `lowCos m (n + 1)` (`45°` first, then
the exact turns of the orbit) give every axis of the staircase of `ℝⁿ⁺²` screen length at most
`m`: axes `2, …` have exactly `m`, and axes `0` and `1` have `(1 + orbit m n) √2 / 2`. -/
lemma screenLength_low_le {m : ℝ} {n : ℕ} (hm0 : 0.9 ≤ m) (hm : m < 1)
    (horb : ∀ j ≤ n, 0 ≤ orbit m j ∧ orbit m j ≤ 0.4143) (hlast : 1 + orbit m n ≤ √2 * m)
    (k : Fin (n + 1 + 1)) :
    screenLength (staircase (lowSin m (n + 1)) (lowCos m (n + 1)) (n + 1)) k ≤ m := by
  have hpos : ∀ i, 1 ≤ i → i < n + 1 →
      0 ≤ lowSin m (n + 1) i ∧ 0 ≤ lowCos m (n + 1) i := by
    intro i hi1 hin
    obtain ⟨h₀, h₁⟩ := horb (n + 1 - 1 - i) (by omega)
    rw [lowSin, lowCos, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact turn_nonneg' hm0 hm.le h₀ h₁
  have htail := tail_low hpos
  have hT1 : tail (lowSin m (n + 1)) (lowCos m (n + 1)) (n + 1) 1 = orbit m n := by
    have := htail n (by omega)
    rwa [show n + 1 - n = 1 by omega] at this
  have hs0 : |√2 / 2| = √2 / 2 := abs_of_nonneg (by positivity)
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hfirst : √2 / 2 + √2 / 2 * orbit m n ≤ m := by
    nlinarith [Real.sqrt_nonneg 2]
  induction k using Fin.cases with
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

/-- **The best scale is at least `1 / m`** when the orbit stays in `[0, 0.4143]` up to step `n`
and `1 + orbit m n ≤ √2 m`, for `0.9 ≤ m < 1`: every `μ ∈ (0, 1 / m)` passes with the orbit's
turns (`screenLength_low_le`). -/
theorem le_staircaseScale {m : ℝ} {n : ℕ} (hm0 : 0.9 ≤ m) (hm : m < 1)
    (horb : ∀ j ≤ n, 0 ≤ orbit m j ∧ orbit m j ≤ 0.4143) (hlast : 1 + orbit m n ≤ √2 * m) :
    1 / m ≤ staircaseScale (n + 1) := by
  have hmem : ∀ μ, 0 < μ → μ < 1 / m → μ ∈ {μ : ℝ | 0 < μ ∧ ∃ c s : ℕ → ℝ,
      (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧ ∀ k, μ * screenLength (staircase c s (n + 1)) k < 1} := by
    intro μ hμ hμm
    refine ⟨hμ, lowSin m (n + 1), lowCos m (n + 1), fun i => ?_, fun k => ?_⟩
    · by_cases hi : i = 0
      · rw [lowSin, lowCos, ite_eq_left hi, ite_eq_left hi]
        have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        linarith [show (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = √2 ^ 2 / 2 by ring]
      · rw [lowSin, lowCos, ite_eq_right hi, ite_eq_right hi]
        exact turn_sq (by nlinarith) _
    · have hL := screenLength_low_le hm0 hm horb hlast k
      have hμm' : μ * m < 1 := by
        rwa [lt_div_iff₀ (by linarith)] at hμm
      nlinarith
  by_contra hc
  rw [not_le] at hc
  have hm1 : 0 < 1 / m := by positivity
  set S := staircaseScale (n + 1) with hS
  have hμ := hmem ((max S 0 + 1 / m) / 2) (by
    have := le_max_right S 0
    linarith) (by
    rcases le_total S 0 with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith)
  have hle := le_csSup (bddAbove_scales (by omega : 1 ≤ n + 1)) hμ
  rw [← staircaseScale, ← hS] at hle
  have := le_max_left S 0
  have : max S 0 < 1 / m := by
    rcases le_total S 0 with h | h
    · rw [max_eq_right h]
      exact hm1
    · rw [max_eq_left h]
      exact hc
  linarith

/-- **The tails of turns that keep every axis at most `m`**: for `n ≥ 1` and `0.9 ≤ m < 1`, the
tails `v j = tail c s n (n - j)` have `v 0 = 0`, `0 ≤ v j ≤ √2 m - 1` for `j ≤ n - 1`, and
`F m (v j) ≤ v (j + 1)` for `j < n - 1`.

Proof steps:
* The first plane gives `1 + tail 1 ≤ √2 m` (`one_add_le_sqrt_two_mul`), and the tails decrease
  in `k` (`le_add_mul_of_le`), so `tail k ≤ tail 1` for `k ≥ 1`.
* Step `k = n - j - 1 ≥ 1` turns by `(|c k|, |s k|)` with `|s k| + |c k| v j ≤ m`, and leaves
  `v (j + 1) = |c k| + |s k| v j ≥ F m (v j)` (`F_le_of_turn`). -/
lemma tails_of_le {m : ℝ} {n : ℕ} (hn : 1 ≤ n) (hm0 : 0.9 ≤ m) (hm : m < 1) {c s : ℕ → ℝ}
    (hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1) (hL : ∀ k, screenLength (staircase c s n) k ≤ m) :
    tail c s n (n - 0) = 0 ∧
      (∀ j ≤ n - 1, 0 ≤ tail c s n (n - j) ∧ tail c s n (n - j) ≤ √2 * m - 1) ∧
      ∀ j < n - 1, F m (tail c s n (n - j)) ≤ tail c s n (n - (j + 1)) := by
  have hab : ∀ i, |c i| ^ 2 + |s i| ^ 2 = 1 := fun i => by simpa [sq_abs] using hcs i
  have hstep : ∀ j < n, |s j| + |c j| * tail c s n (j + 1) ≤ m := fun j hj => by
    have := hL ⟨j + 1, by omega⟩
    rwa [screenLength_staircase_succ c s hj] at this
  have hU0 : tail c s n 0 ≤ m := by
    have := hL 0
    rwa [screenLength_staircase_zero] at this
  have hA : 1 + tail c s n 1 ≤ √2 * m := by
    refine one_add_le_sqrt_two_mul (abs_nonneg _) (abs_nonneg _) (hab 0) (tail_nonneg ..) hm ?_
      (hstep 0 (by omega))
    rw [← tail_eq c s (by omega : 0 < n)]
    exact hU0
  have hmono : ∀ k < n, tail c s n (k + 1) ≤ tail c s n k := fun k hk => by
    rw [tail_eq c s hk]
    exact le_add_mul_of_le (abs_nonneg _) (abs_nonneg _) (hab k) (tail_nonneg ..) hm (hstep k hk)
  have hle1 : ∀ k, 1 ≤ k → k ≤ n → tail c s n k ≤ tail c s n 1 := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk1 ih => exact fun hkn => (hmono k (by omega)).trans (ih (by omega))
  have hr := sqrt_two_bounds
  refine ⟨by simp, fun j hj => ⟨tail_nonneg .., by linarith [hle1 (n - j) (by omega) (by omega)]⟩,
    fun j hj => ?_⟩
  have hk : n - (j + 1) < n := by omega
  have e : n - (j + 1) + 1 = n - j := by omega
  have hs := hstep (n - (j + 1)) hk
  rw [e] at hs
  rw [tail_eq c s hk, e]
  have hvj : tail c s n (n - j) ≤ 0.4143 := by
    have := hle1 (n - j) (by omega) (by omega)
    nlinarith
  have hak : |c (n - (j + 1))| ≤ 0.4143 := by
    have h1 := hle1 (n - (j + 1)) (by omega) (by omega)
    rw [tail_eq c s hk, e] at h1
    have := mul_nonneg (abs_nonneg (s (n - (j + 1)))) (tail_nonneg c s n (n - j))
    nlinarith
  exact F_le_of_turn hm0 hm (tail_nonneg ..) hvj (abs_nonneg _) hak (abs_nonneg _)
    (hab _) hs

/-- **The best scale is at most `1 / m`** when, for `0.9 ≤ m < 1` and `n ≥ 1`, no sequence `v` has
`v 0 = 0`, `0 ≤ v j ≤ √2 m - 1` for `j ≤ n - 1` and `F m (v j) ≤ v (j + 1)` for `j < n - 1`: a scale
`μ > 1 / m` would need turns with every screen length below `m`, whose tails are such a sequence
(`tails_of_le`). -/
theorem staircaseScale_le {m : ℝ} {n : ℕ} (hn : 1 ≤ n) (hm0 : 0.9 ≤ m) (hm : m < 1)
    (hno : ∀ v : ℕ → ℝ, v 0 = 0 → (∀ j ≤ n - 1, 0 ≤ v j ∧ v j ≤ √2 * m - 1) →
      (∀ j < n - 1, F m (v j) ≤ v (j + 1)) → False) :
    staircaseScale n ≤ 1 / m := by
  refine csSup_le (nonempty_scales hn) fun μ ⟨hμ, c, s, hcs, hL⟩ => ?_
  by_contra hc
  rw [not_le] at hc
  have hL' : ∀ k, screenLength (staircase c s n) k ≤ m := fun k => by
    have h1 := hL k
    have h2 : 1 < μ * m := by
      rwa [div_lt_iff₀ (by linarith)] at hc
    by_contra h3
    rw [not_le] at h3
    nlinarith
  obtain ⟨h₀, h₁, h₂⟩ := tails_of_le hn hm0 hm hcs hL'
  exact hno (fun j => tail c s n (n - j)) h₀ h₁ h₂

end Nieuwland.HigherDimensions.Hypercube.Proof
