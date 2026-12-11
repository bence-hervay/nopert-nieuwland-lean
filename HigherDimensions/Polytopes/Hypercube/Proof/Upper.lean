import HigherDimensions.Polytopes.Hypercube.Proof.Lengths
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The staircase does not reach the scale `1 + 81 / 9ᵈ`

For every choice of turns, some axis of `staircase c s n` has screen length above
`1 / (1 + 81 / 9ⁿ⁺¹)` (`exists_lt_mul_screenLength`): through its screen lengths, the staircase
passes the hypercube of `ℝⁿ⁺¹` scaled only by less than `1 + 81 / 9ⁿ⁺¹`.

With `aᵢ = |c i|`, `bᵢ = |s i|` and the tails `U k = tail c s n k` (`Proof.Lengths`), suppose every
axis has screen length at most `m < 1`. The proof follows the tails from the last step down.

* The last axis has screen length `b_{n-1} ≤ m`, so the first tail `U (n - 1) = a_{n-1}` has
  `U (n - 1) ^ 2 ≥ q = 1 - m ^ 2`.
* A step with `b + a t ≤ m < 1` takes the tail `t` to `X = a + b t ≥ t`, with
  `1 / X ^ 2 ≤ 1 / (9 t ^ 2) + 5 / 9` while `t ≤ 21 / 50` (`one_div_sq_le`): the constraint
  forces `a (1 + t ^ 2) ≥ 2 t`, so `X ≥ a + (1 - a ^ 2) t ≥ t (3 + t ^ 4) / (1 + t ^ 2) ^ 2`.
* The first two axes have screen lengths `a₀ + b₀ U 1` and `b₀ + a₀ U 1`, so
  `1 + U 1 ≤ √2 m` (`one_add_le_sqrt_two_mul`): every turn of the first plane leaves one of them at
  least `min (1, (1 + U 1) / √2)`.

So the tails grow, `U 1 < √2 - 1`, and `1 / U 1 ^ 2 ≤ 1 / (9ⁿ⁻² q) + 5 / 8 (1 - 1 / 9ⁿ⁻²)`.
For `m = 1 / (1 + 81 / 9ⁿ⁺¹)` the right side is at most `5.3`, below `1 / (√2 - 1) ^ 2 > 5.8`.
-/

open Finset

namespace Nieuwland.HigherDimensions.Hypercube.Proof

/-- The first plane, in the case `b ≤ a`. -/
lemma one_add_le_sqrt_two_mul_aux {a b t m : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hab : a ^ 2 + b ^ 2 = 1) (ht : 0 ≤ t) (hm : m < 1) (h : a + b * t ≤ m) :
    1 + t ≤ √2 * m := by
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hk : 1 ≤ a + (√2 - 1) * b := by
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 hba)) (sub_nonneg.2 hr1),
      mul_nonneg hb (sub_nonneg.2 hr1)]
  have hm0 : 0 ≤ m := by nlinarith [mul_nonneg hb ht]
  by_contra hc
  rw [not_le] at hc
  have e₁ : 0 ≤ (a - b) * (1 - m) := mul_nonneg (by linarith) (by linarith)
  have e₂ : 0 ≤ m * (a + (√2 - 1) * b - 1) := mul_nonneg hm0 (by linarith)
  have e₃ : b * (1 + t - √2 * m) ≤ 0 := by nlinarith
  have hb0 : b = 0 := by
    by_contra hne
    have := mul_pos (lt_of_le_of_ne hb (Ne.symm hne)) (sub_pos.2 hc)
    linarith
  subst hb0
  have ha : a = 1 := by nlinarith
  linarith

/-- **The first plane.** If both `a + b t ≤ m` and `b + a t ≤ m < 1` for a turn `a ^ 2 + b ^ 2 = 1`
(`a, b ≥ 0`), then `1 + t ≤ √2 m`. With `b ≤ a`,
`a + b t - m = b (1 + t - √2 m) + (a - b) (1 - m) + m (a + (√2 - 1) b - 1)`, and
`a + (√2 - 1) b ≥ 1`. -/
lemma one_add_le_sqrt_two_mul {a b t m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (ht : 0 ≤ t) (hm : m < 1) (h₀ : a + b * t ≤ m)
    (h₁ : b + a * t ≤ m) : 1 + t ≤ √2 * m := by
  rcases le_total b a with h | h
  · exact one_add_le_sqrt_two_mul_aux hb h hab ht hm h₀
  · exact one_add_le_sqrt_two_mul_aux ha h (by linarith) ht hm h₁

/-- Under the constraint `b + a t ≤ m < 1` of a turn `a ^ 2 + b ^ 2 = 1` (`a, b ≥ 0`):
`a > 0` and `a (1 + t ^ 2) ≥ 2 t`. -/
lemma two_mul_le_of_le {a b t m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (hm : m < 1) (h : b + a * t ≤ m) : 0 < a ∧ 2 * t ≤ a * (1 + t ^ 2) := by
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with ha | ha
    · exact ha
    · subst ha
      nlinarith
  refine ⟨ha0, ?_⟩
  have hb' : b ≤ 1 - a * t := by linarith
  have hsq : b ^ 2 ≤ (1 - a * t) ^ 2 := pow_le_pow_left₀ hb hb' 2
  have : a * (2 * t) ≤ a * (a * (1 + t ^ 2)) := by nlinarith
  exact le_of_mul_le_mul_left this ha0

/-- **A step does not shrink the tail**: under the constraint `b + a t ≤ m < 1`,
`t ≤ a + b t`. -/
lemma le_add_mul_of_le {a b t m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (ht : 0 ≤ t) (hm : m < 1) (h : b + a * t ≤ m) : t ≤ a + b * t := by
  obtain ⟨ha0, hp⟩ := two_mul_le_of_le ha hb hab hm h
  rcases le_total t 1 with ht1 | ht1
  · nlinarith [mul_nonneg hb ht]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 ht1), mul_nonneg hb ht]

/-- **The tail recursion's bound.** Under the constraint `b + a t ≤ m < 1` of a turn
`a ^ 2 + b ^ 2 = 1` (`a, b ≥ 0`) with `0 < t ≤ 21 / 50`, the next tail `X = a + b t` has
`1 / X ^ 2 ≤ 1 / (9 t ^ 2) + 5 / 9`.

Proof steps:
* `p = a (1 + t ^ 2) - 2 t ≥ 0` (`two_mul_le_of_le`), and `a ≤ 1`, `b ≥ b ^ 2 = 1 - a ^ 2`.
* `Y = a + (1 - a ^ 2) t ≤ X`, and `Y (1 + t ^ 2) ^ 2 - t (3 + t ^ 4) = p (1 - 3 t ^ 2 - t p) ≥ 0`.
* `9 (1 + u) ^ 4 ≤ (1 + 5 u) (3 + u ^ 2) ^ 2` for `u = t ^ 2 ≤ 0.18`: the difference is
  `u (9 - 48 u - 6 u ^ 2 - 8 u ^ 3 + 5 u ^ 4)`.
* So `9 t ^ 2 ≤ (1 + 5 t ^ 2) X ^ 2`. -/
lemma one_div_sq_le {a b t m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (ht : 0 < t) (ht' : t ≤ 21 / 50) (hm : m < 1) (h : b + a * t ≤ m) :
    1 / (a + b * t) ^ 2 ≤ 1 / (9 * t ^ 2) + 5 / 9 := by
  obtain ⟨ha0, hp⟩ := two_mul_le_of_le ha hb hab hm h
  have ha1 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  set p := a * (1 + t ^ 2) - 2 * t with hp_def
  have hp0 : 0 ≤ p := by linarith
  have htp : t * p ≤ t * (1 - t) ^ 2 := by
    have : p ≤ (1 - t) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this ht.le
  have hfac : 0 ≤ 1 - 3 * t ^ 2 - t * p := by nlinarith
  have hY : t * (3 + t ^ 4) ≤ (a + (1 - a ^ 2) * t) * (1 + t ^ 2) ^ 2 := by
    have hid : (a + (1 - a ^ 2) * t) * (1 + t ^ 2) ^ 2 - t * (3 + t ^ 4) =
        p * (1 - 3 * t ^ 2 - t * p) := by
      rw [hp_def]
      ring
    nlinarith [mul_nonneg hp0 hfac]
  have hXY : a + (1 - a ^ 2) * t ≤ a + b * t := by
    have : 1 - a ^ 2 ≤ b := by nlinarith
    nlinarith
  have hD : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have hX : t * (3 + t ^ 4) ≤ (a + b * t) * (1 + t ^ 2) ^ 2 :=
    hY.trans (mul_le_mul_of_nonneg_right hXY hD.le)
  have hu : t ^ 2 ≤ 9 / 50 := by nlinarith
  have hpoly : 9 * (1 + t ^ 2) ^ 4 ≤ (1 + 5 * t ^ 2) * (3 + t ^ 4) ^ 2 := by
    have hu0 : 0 ≤ t ^ 2 := sq_nonneg t
    have hq : 0 ≤ 9 - 48 * t ^ 2 - 6 * (t ^ 2) ^ 2 - 8 * (t ^ 2) ^ 3 + 5 * (t ^ 2) ^ 4 := by
      nlinarith [pow_le_pow_left₀ hu0 hu 2, pow_le_pow_left₀ hu0 hu 3, pow_nonneg hu0 4]
    nlinarith [mul_nonneg hu0 hq]
  have ht3 : 0 < t * (3 + t ^ 4) := by positivity
  have hsq : (t * (3 + t ^ 4)) ^ 2 ≤ ((a + b * t) * (1 + t ^ 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ ht3.le hX 2
  have hX0 : 0 < a + b * t := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hmain : 9 * t ^ 2 ≤ (1 + 5 * t ^ 2) * (a + b * t) ^ 2 := by
    have h4 : 0 < (1 + t ^ 2) ^ 4 := by positivity
    have : 9 * t ^ 2 * (1 + t ^ 2) ^ 4 ≤ (1 + 5 * t ^ 2) * (a + b * t) ^ 2 * (1 + t ^ 2) ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hpoly (sq_nonneg t)]
    exact le_of_mul_le_mul_right this h4
  have hsum : 1 / (9 * t ^ 2) + 5 / 9 = (1 + 5 * t ^ 2) / (9 * t ^ 2) := by
    field_simp
  rw [hsum, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The staircase does not reach the scale `1 + 81 / 9ⁿ⁺¹`**: for every choice of
turns `c i ^ 2 + s i ^ 2 = 1`, some axis of `staircase c s n` has screen length above
`1 / (1 + 81 / 9ⁿ⁺¹)`.

Proof steps:
* Otherwise every axis has screen length at most `m = 1 / (1 + x)`, `x = 81 / 9ⁿ⁺¹`, and with the
  tails `U k = tail c s n k`, each step `k < n` has `|s k| + |c k| U (k + 1) ≤ m`.
* The first plane gives `1 + U 1 ≤ √2 m`, so `U 1 < 0.4143`; for `n = 1`, `U 1 = 0` and `m = 1 / 2`.
* The tails do not shrink (`le_add_mul_of_le`), so `U (n - 1) ≤ U k ≤ U 1` for `1 ≤ k ≤ n - 1`.
* `U (n - 1) = |c (n - 1)|` and `|s (n - 1)| ≤ m`, so `U (n - 1) ^ 2 ≥ q = 1 - m ^ 2`.
* By `one_div_sq_le`, `1 / U (n - 1 - i) ^ 2 ≤ 1 / (9 ^ i q) + 5 / 8 (1 - 1 / 9 ^ i)` for
  `i ≤ n - 2`.
* At `i = n - 2`, with `x 9ⁿ⁻² = 1 / 9` and `q (1 + x) ^ 2 = x (2 + x)`, the right side is
  `9 (1 + x) ^ 2 / (2 + x) + 5 / 8 (1 - 9 x) ≤ 5.3`, while `1 / U 1 ^ 2 > 5.3`. -/
theorem exists_lt_mul_screenLength (n : ℕ) (hn : 1 ≤ n) (c s : ℕ → ℝ)
    (hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1) :
    ∃ k, 1 < (1 + 81 / 9 ^ (n + 1)) * screenLength (staircase c s n) k := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  set x : ℝ := 81 / 9 ^ (n + 1) with hx_def
  have hx : 0 < x := by positivity
  set m : ℝ := 1 / (1 + x) with hm_def
  have hm1 : m < 1 := by
    rw [hm_def, div_lt_one (by linarith)]
    linarith
  have hm0 : 0 < m := by positivity
  have hL : ∀ k, screenLength (staircase c s n) k ≤ m := fun k => by
    rw [hm_def, le_div_iff₀ (by linarith)]
    linarith [hcon k]
  have hab : ∀ i, |c i| ^ 2 + |s i| ^ 2 = 1 := fun i => by simpa [sq_abs] using hcs i
  have hstep : ∀ j < n, |s j| + |c j| * tail c s n (j + 1) ≤ m := fun j hj => by
    have := hL ⟨j + 1, by omega⟩
    rwa [screenLength_staircase_succ c s hj] at this
  have hU0 : tail c s n 0 ≤ m := by
    have := hL 0
    rwa [screenLength_staircase_zero] at this
  have hA : 1 + tail c s n 1 ≤ √2 * m := by
    refine one_add_le_sqrt_two_mul (abs_nonneg _) (abs_nonneg _) (hab 0) (tail_nonneg ..) hm1 ?_
      (hstep 0 (by omega))
    rw [← tail_eq c s (by omega : 0 < n)]
    exact hU0
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr' : √2 < 1.4143 := by nlinarith [Real.sqrt_nonneg 2]
  have hU1 : tail c s n 1 < 0.4143 := by nlinarith
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    have hx1 : x = 1 := by
      rw [hx_def]
      norm_num
    have hm2 : m = 1 / 2 := by
      rw [hm_def, hx1]
      norm_num
    rw [tail_self, hm2] at hA
    nlinarith
  have hmono : ∀ k < n, tail c s n (k + 1) ≤ tail c s n k := fun k hk => by
    rw [tail_eq c s hk]
    exact le_add_mul_of_le (abs_nonneg _) (abs_nonneg _) (hab k) (tail_nonneg ..) hm1 (hstep k hk)
  have hle1 : ∀ k, 1 ≤ k → k ≤ n → tail c s n k ≤ tail c s n 1 := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk1 ih => exact fun hkn => (hmono k (by omega)).trans (ih (by omega))
  have hge : ∀ j, j ≤ n - 1 → tail c s n (n - 1) ≤ tail c s n (n - 1 - j) := by
    intro j
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih =>
      intro hj
      have h := hmono (n - 1 - (j + 1)) (by omega)
      rw [show n - 1 - (j + 1) + 1 = n - 1 - j by omega] at h
      exact (ih (by omega)).trans h
  have hlast : tail c s n (n - 1) = |c (n - 1)| := by
    rw [tail_eq c s (by omega : n - 1 < n), Nat.sub_add_cancel (by omega), tail_self]
    ring
  have hbl : |s (n - 1)| ≤ m := by
    have := hstep (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), tail_self] at this
    linarith
  set q : ℝ := 1 - m ^ 2 with hq_def
  have hq : q ≤ tail c s n (n - 1) ^ 2 := by
    rw [hlast]
    nlinarith [hab (n - 1), abs_nonneg (s (n - 1))]
  have hq0 : 0 < q := by nlinarith
  have hpos : 0 < tail c s n (n - 1) := by nlinarith [tail_nonneg c s n (n - 1)]
  have hiter : ∀ i, i ≤ n - 2 →
      1 / tail c s n (n - 1 - i) ^ 2 ≤ 1 / (9 ^ i * q) + 5 / 8 * (1 - 1 / 9 ^ i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using one_div_le_one_div_of_le hq0 hq
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      obtain ⟨k, hk1, hk2⟩ : ∃ k, n - 1 - (i + 1) = k ∧ n - 1 - i = k + 1 := ⟨_, rfl, by omega⟩
      rw [hk1]
      rw [hk2] at ih
      have ht0 : 0 < tail c s n (k + 1) :=
        hpos.trans_le (by have := hge i (by omega); rwa [hk2] at this)
      have ht1 : tail c s n (k + 1) ≤ 21 / 50 := by
        have := hle1 (k + 1) (by omega) (by omega)
        linarith
      have h := one_div_sq_le (abs_nonneg _) (abs_nonneg _) (hab k) ht0 ht1 hm1
        (hstep k (by omega))
      rw [← tail_eq c s (by omega : k < n)] at h
      have h9 : (0 : ℝ) < 9 ^ i := by positivity
      calc 1 / tail c s n k ^ 2 ≤ 1 / (9 * tail c s n (k + 1) ^ 2) + 5 / 9 := h
        _ = 1 / tail c s n (k + 1) ^ 2 / 9 + 5 / 9 := by
          field_simp
        _ ≤ (1 / (9 ^ i * q) + 5 / 8 * (1 - 1 / 9 ^ i)) / 9 + 5 / 9 := by gcongr
        _ = 1 / (9 ^ (i + 1) * q) + 5 / 8 * (1 - 1 / 9 ^ (i + 1)) := by
          field_simp
          ring
  have h := hiter (n - 2) le_rfl
  rw [show n - 1 - (n - 2) = 1 by omega] at h
  have hQ : (0 : ℝ) < 9 ^ (n - 2) := by positivity
  have hxQ : x * 9 ^ (n - 2) = 1 / 9 := by
    rw [hx_def, show n + 1 = n - 2 + 3 by omega, pow_add]
    field_simp
    norm_num
  have hx9 : x ≤ 1 / 9 := by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9) (n := n - 2)]
  have hqx : q * (1 + x) ^ 2 = x * (2 + x) := by
    rw [hq_def, hm_def]
    field_simp
    ring
  have e₁ : 1 / (9 ^ (n - 2) * q) = 9 * (1 + x) ^ 2 / (2 + x) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-9 * 9 ^ (n - 2)) * hqx + (-9 * (2 + x)) * hxQ
  have e₂ : 1 / (9 : ℝ) ^ (n - 2) = 9 * x := by
    rw [div_eq_iff hQ.ne']
    linarith
  have hR : 9 * (1 + x) ^ 2 / (2 + x) ≤ 53 / 10 - 5 / 8 * (1 - 9 * x) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hU1' : 0 < tail c s n 1 := hpos.trans_le (hle1 (n - 1) (by omega) (by omega))
  have hL1 : 53 / 10 < 1 / tail c s n 1 ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  rw [e₁, e₂] at h
  linarith

end Nieuwland.HigherDimensions.Hypercube.Proof
