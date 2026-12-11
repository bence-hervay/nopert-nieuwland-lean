import HigherDimensions.Polytopes.Hypercube.Limit
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The sequences `x` and `a`, and the constants `γ` and `h`

`P y = y (3 - y ^ 2) / (1 + y ^ 2)` is increasing on `[0, √2 - 1]`, from `P 0 = 0` to
`P (√2 - 1) = 1`, with slope between `1` and `3` (`sub_le_P_sub`, `P_sub_le`). So `a (k + 1)` is the
unique root in `(0, a k)` of `P y = a k` (`a_succ_spec`), it lies in `(0, √2 - 1]`, and
`a 1 = √2 - 1` (`a_one`).

`3ᵏ a k` increases, since `P y ≤ 3 y`, and `3ᵏ a k (1 + a k ^ 2)` decreases, since
`3 y (1 + y ^ 2) ≤ P y (1 + P y ^ 2)` on `[0, √2 - 1]` (`three_mul_le_P_mul`). So
`3ᵏ a k ≤ h ≤ 3ᵏ a k (1 + a k ^ 2)` (`le_h`, `h_le`).

`x k / 3ᵏ` increases, since `√(1 + x ^ 2) ≥ x`, and its increments are at most
`1 / (2 x k 3ᵏ⁺¹)`, since `√(1 + x ^ 2) - x ≤ 1 / (2 x)`. So
`x k / 3ᵏ ≤ γ ≤ x k / 3ᵏ + 3 / (16 · 3ᵏ x k)` for `k ≥ 1` (`le_γ`, `γ_le`).
-/

open Filter Topology Set

namespace Nieuwland.HigherDimensions.Hypercube.Proof

/-- The map of the top steps, `P y = y (3 - y ^ 2) / (1 + y ^ 2)`. -/
noncomputable def P (y : ℝ) : ℝ :=
  y * (3 - y ^ 2) / (1 + y ^ 2)

/-- `1.4142 < √2 < 1.4143`. -/
lemma sqrt_two_bounds : 1.4142 < √2 ∧ √2 < 1.4143 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- `P y - P x = (y - x) (3 - x ^ 2 - y ^ 2 - 4 x y - x ^ 2 y ^ 2) / ((1 + x ^ 2) (1 + y ^ 2))`. -/
lemma P_sub (x y : ℝ) : P y - P x =
    (y - x) * (3 - x ^ 2 - y ^ 2 - 4 * x * y - x ^ 2 * y ^ 2) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
  have hx : 1 + x ^ 2 ≠ 0 := by positivity
  have hy : 1 + y ^ 2 ≠ 0 := by positivity
  unfold P
  field_simp
  ring

/-- **`P` has slope at least `1` on `[0, 0.4143]`**: there
`(1 + x ^ 2) (1 + y ^ 2) ≤ 3 - x ^ 2 - y ^ 2 - 4 x y - x ^ 2 y ^ 2`, as
`(x + y) ^ 2 + x ^ 2 y ^ 2 ≤ 1`. -/
lemma sub_le_P_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.4143) :
    y - x ≤ P y - P x := by
  rw [P_sub, le_div_iff₀ (by positivity)]
  have hx' : x ≤ 0.4143 := hxy.trans hy
  have hxx : x * x ≤ 0.4143 * 0.4143 := mul_le_mul hx' hx' hx (by norm_num)
  have hyy : y * y ≤ 0.4143 * 0.4143 := mul_le_mul hy hy (hx.trans hxy) (by norm_num)
  have hxy' : x * y ≤ 0.4143 * 0.4143 := mul_le_mul hx' hy (hx.trans hxy) (by norm_num)
  have hQ : (1 + x ^ 2) * (1 + y ^ 2) ≤ 3 - x ^ 2 - y ^ 2 - 4 * x * y - x ^ 2 * y ^ 2 := by
    nlinarith [mul_le_mul hxx hyy (mul_nonneg (hx.trans hxy) (hx.trans hxy)) (by norm_num)]
  exact mul_le_mul_of_nonneg_left hQ (sub_nonneg.2 hxy)

/-- `P` has slope at most `3` on `[0, ∞)`. -/
lemma P_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : P y - P x ≤ 3 * (y - x) := by
  rw [P_sub, div_le_iff₀ (by positivity)]
  have hy := hx.trans hxy
  nlinarith [mul_nonneg (sub_nonneg.2 hxy)
    (show 0 ≤ 3 * ((1 + x ^ 2) * (1 + y ^ 2)) - (3 - x ^ 2 - y ^ 2 - 4 * x * y - x ^ 2 * y ^ 2)
      by nlinarith [mul_nonneg hx hy, mul_nonneg (sq_nonneg x) (sq_nonneg y)])]

/-- `P` is strictly increasing on `[0, 0.4143]`. -/
lemma P_lt_P {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 0.4143) : P x < P y := by
  have := sub_le_P_sub hx hxy.le hy
  linarith

@[simp]
lemma P_zero : P 0 = 0 := by
  simp [P]

/-- `P (√2 - 1) = 1`. -/
lemma P_sqrt_two_sub_one : P (√2 - 1) = 1 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hD : (1 : ℝ) + (√2 - 1) ^ 2 ≠ 0 := by positivity
  rw [P, div_eq_one_iff_eq hD]
  nlinarith

/-- `P y ≤ 3 y` for `y ≥ 0`. -/
lemma P_le_three_mul {y : ℝ} (hy : 0 ≤ y) : P y ≤ 3 * y := by
  rw [P, div_le_iff₀ (by positivity)]
  nlinarith [pow_nonneg hy 3]

/-- `2 y ≤ P y` for `0 ≤ y ≤ 0.4143`. -/
lemma two_mul_le_P {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.4143) : 2 * y ≤ P y := by
  rw [P, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hy (show 0 ≤ 1 - 3 * y ^ 2 by nlinarith)]

/-- `y < P y` for `0 < y < 1`. -/
lemma lt_P {y : ℝ} (hy : 0 < y) (hy' : y < 1) : y < P y := by
  rw [P, lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos hy (show 0 < 1 - y ^ 2 by nlinarith)]

/-- A point `0 ≤ z < 1` with `P z ≤ 1` lies in `[0, √2 - 1]`:
`1 - P z = (1 - z) (1 - 2 z - z ^ 2) / (1 + z ^ 2)`. -/
lemma le_of_P_le_one {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (hP : P z ≤ 1) : z ≤ √2 - 1 := by
  rw [P, div_le_iff₀ (by positivity)] at hP
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  have hq : (z + 1) ^ 2 ≤ 2 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (sub_pos.2 hz') (show 0 < (z + 1) ^ 2 - 2 by linarith)]
  nlinarith

/-- `P` is continuous. -/
lemma continuous_P : Continuous P :=
  Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity

/-- **The majorant of `3ᵏ a k`**: `3 y (1 + y ^ 2) ≤ P y (1 + P y ^ 2)` for `0 ≤ y ≤ 0.4143`.

Proof steps:
* With `D = 1 + y ^ 2` and `P y D = y (3 - y ^ 2)`, multiply by `D ^ 3`.
* `y (3 - y ^ 2) D ^ 2 + (y (3 - y ^ 2)) ^ 3 - 3 y D ^ 4` is
  `4 y ^ 3 (5 - 11 y ^ 2 - y ^ 4 - y ^ 6) ≥ 0`. -/
lemma three_mul_le_P_mul {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.4143) :
    3 * y * (1 + y ^ 2) ≤ P y * (1 + P y ^ 2) := by
  set D : ℝ := 1 + y ^ 2 with hD_def
  have hD : 0 < D := by positivity
  have hp : P y * D = y * (3 - y ^ 2) := by
    rw [P, div_mul_cancel₀ _ hD.ne']
  have hy2 : y ^ 2 ≤ 0.1717 := by nlinarith
  have hpoly : 0 ≤ 5 - 11 * y ^ 2 - y ^ 4 - y ^ 6 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg y) hy2 2, pow_le_pow_left₀ (sq_nonneg y) hy2 3]
  have key : 3 * y * D * D ^ 3 ≤ P y * (1 + P y ^ 2) * D ^ 3 := by
    have e : P y * (1 + P y ^ 2) * D ^ 3 = (P y * D) * D ^ 2 + (P y * D) ^ 3 := by ring
    rw [e, hp]
    have hid : y * (3 - y ^ 2) * D ^ 2 + (y * (3 - y ^ 2)) ^ 3 - 3 * y * D * D ^ 3 =
        4 * y ^ 3 * (5 - 11 * y ^ 2 - y ^ 4 - y ^ 6) := by
      rw [hD_def]
      ring
    nlinarith [mul_nonneg (pow_nonneg hy 3) hpoly]
  exact le_of_mul_le_mul_right key (by positivity)

/-- **`a (k + 1)` is the unique root in `(0, a k)` of `P y = a k`**, and it lies in
`(0, √2 - 1]`, when `0 < a k ≤ 1`.

Proof steps:
* `P 0 = 0 < a k ≤ 1 = P (√2 - 1)`, so `P y = a k` for some `y ∈ (0, √2 - 1]`
  (`intermediate_value_Icc`), and `y < P y = a k`.
* A root `z ∈ (0, a k)` has `P z ≤ 1`, so `z ≤ √2 - 1`, and `P` is injective there.
* So the set of roots is `{y}`, and its infimum is `y`. -/
lemma a_succ_spec (k : ℕ) (h0 : 0 < Limit.a k) (h1 : Limit.a k ≤ 1) :
    0 < Limit.a (k + 1) ∧ Limit.a (k + 1) < Limit.a k ∧ P (Limit.a (k + 1)) = Limit.a k ∧
      Limit.a (k + 1) ≤ √2 - 1 ∧
      ∀ z, 0 < z → z < Limit.a k → P z = Limit.a k → z = Limit.a (k + 1) := by
  have hA := sqrt_two_bounds
  obtain ⟨y, ⟨hy0, hyA⟩, hPy⟩ : ∃ y ∈ Icc 0 (√2 - 1), P y = Limit.a k :=
    intermediate_value_Icc (by linarith) continuous_P.continuousOn
      ⟨by rw [P_zero]; exact h0.le, by rw [P_sqrt_two_sub_one]; exact h1⟩
  have hy0' : 0 < y := by
    rcases hy0.lt_or_eq with h | h
    · exact h
    · rw [← h, P_zero] at hPy
      linarith
  have hyk : y < Limit.a k := by
    rw [← hPy]
    exact lt_P hy0' (by linarith)
  have huniq : ∀ z, 0 < z → z < Limit.a k → P z = Limit.a k → z = y := by
    intro z hz0 hzk hPz
    have hzA : z ≤ √2 - 1 := le_of_P_le_one hz0.le (by linarith) (by rw [hPz]; exact h1)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := P_lt_P hz0.le hlt (by linarith)
      linarith
    · have := P_lt_P hy0 hlt (by linarith)
      linarith
  have hset : {z : ℝ | 0 < z ∧ z < Limit.a k ∧ z * (3 - z ^ 2) / (1 + z ^ 2) = Limit.a k} =
      {y} := by
    ext z
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact huniq z h₁ h₂ h₃
    · rintro rfl
      exact ⟨hy0', hyk, hPy⟩
  have ha : Limit.a (k + 1) = y := by
    rw [Limit.a, hset, csInf_singleton]
  rw [ha]
  exact ⟨hy0', hyk, hPy, hyA, huniq⟩

/-- `0 < a k ≤ 1`. -/
lemma a_bounds (k : ℕ) : 0 < Limit.a k ∧ Limit.a k ≤ 1 := by
  induction k with
  | zero => exact ⟨by simp [Limit.a], by simp [Limit.a]⟩
  | succ k ih =>
    obtain ⟨h₀, h₁, -⟩ := a_succ_spec k ih.1 ih.2
    exact ⟨h₀, by linarith [ih.2]⟩

lemma a_pos (k : ℕ) : 0 < Limit.a k :=
  (a_bounds k).1

lemma P_a_succ (k : ℕ) : P (Limit.a (k + 1)) = Limit.a k :=
  (a_succ_spec k (a_bounds k).1 (a_bounds k).2).2.2.1

lemma a_succ_le (k : ℕ) : Limit.a (k + 1) ≤ √2 - 1 :=
  (a_succ_spec k (a_bounds k).1 (a_bounds k).2).2.2.2.1

/-- `a 1 = √2 - 1`: `P (a 1) = 1 = P (√2 - 1)`, and `P` is injective on `[0, √2 - 1]`. -/
lemma a_one : Limit.a 1 = √2 - 1 := by
  have hA := sqrt_two_bounds
  have h1 := P_a_succ 0
  have h2 := a_succ_le 0
  rw [show Limit.a 0 = 1 from rfl] at h1
  by_contra hne
  have := P_lt_P (a_pos 1).le (lt_of_le_of_ne h2 hne) (by linarith)
  rw [h1, P_sqrt_two_sub_one] at this
  exact lt_irrefl _ this

/-- `3ᵏ a k` increases: `a k = P (a (k + 1)) ≤ 3 a (k + 1)`. -/
lemma three_pow_mul_a_mono : Monotone fun k => (3 : ℝ) ^ k * Limit.a k := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h := P_le_three_mul (a_pos (k + 1)).le
  rw [P_a_succ] at h
  rw [pow_succ]
  nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) k]

/-- `3ᵏ a k (1 + a k ^ 2)` decreases (`three_mul_le_P_mul`). -/
lemma a_majorant_anti :
    Antitone fun k => (3 : ℝ) ^ k * Limit.a k * (1 + Limit.a k ^ 2) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hA := sqrt_two_bounds
  have h := three_mul_le_P_mul (a_pos (k + 1)).le (by linarith [a_succ_le k])
  rw [P_a_succ] at h
  rw [pow_succ]
  nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) k]

lemma three_pow_mul_a_le (k : ℕ) : (3 : ℝ) ^ k * Limit.a k ≤ 2 := by
  have h := a_majorant_anti (Nat.zero_le k)
  simp only [pow_zero, one_mul, show Limit.a 0 = 1 from rfl] at h
  nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) k, a_pos k, sq_nonneg (Limit.a k)]

lemma bddAbove_a : BddAbove (range fun k => (3 : ℝ) ^ k * Limit.a k) :=
  ⟨2, by rintro _ ⟨k, rfl⟩; exact three_pow_mul_a_le k⟩

/-- `3ᵏ a k` tends to `h`. -/
lemma tendsto_a : Tendsto (fun k => (3 : ℝ) ^ k * Limit.a k) atTop (𝓝 Limit.h) :=
  tendsto_atTop_ciSup three_pow_mul_a_mono bddAbove_a

lemma le_h (k : ℕ) : (3 : ℝ) ^ k * Limit.a k ≤ Limit.h :=
  le_ciSup bddAbove_a k

/-- `h ≤ 3ᵏ a k (1 + a k ^ 2)`. -/
lemma h_le (k : ℕ) : Limit.h ≤ (3 : ℝ) ^ k * Limit.a k * (1 + Limit.a k ^ 2) := by
  refine ciSup_le fun j => ?_
  rcases le_total j k with hjk | hkj
  · refine (three_pow_mul_a_mono hjk).trans ?_
    exact le_mul_of_one_le_right (mul_pos (by positivity) (a_pos k)).le
      (by nlinarith [sq_nonneg (Limit.a k)])
  · refine le_trans ?_ (a_majorant_anti hkj)
    exact le_mul_of_one_le_right (mul_pos (by positivity) (a_pos j)).le
      (by nlinarith [sq_nonneg (Limit.a j)])

lemma h_pos : 0 < Limit.h :=
  (mul_pos (pow_pos (by norm_num) 0) (a_pos 0)).trans_le (le_h 0)

lemma x_nonneg (k : ℕ) : 0 ≤ Limit.x k := by
  induction k with
  | zero => simp [Limit.x]
  | succ k ih =>
    rw [Limit.x]
    positivity

lemma x_succ (k : ℕ) : Limit.x (k + 1) = 2 * Limit.x k + √(1 + Limit.x k ^ 2) :=
  rfl

/-- `3 x k ≤ x (k + 1) ≤ 3 x k + 1`. -/
lemma x_succ_bounds (k : ℕ) :
    3 * Limit.x k ≤ Limit.x (k + 1) ∧ Limit.x (k + 1) ≤ 3 * Limit.x k + 1 := by
  have h0 := x_nonneg k
  have hs := Real.sq_sqrt (show 0 ≤ 1 + Limit.x k ^ 2 by positivity)
  have hs0 := Real.sqrt_nonneg (1 + Limit.x k ^ 2)
  rw [x_succ]
  constructor <;> nlinarith

/-- `x (k + 1) - 3 x k = √(1 + x k ^ 2) - x k ≤ 1 / (2 x k)`. -/
lemma x_succ_sub_le {k : ℕ} (hk : 0 < Limit.x k) :
    Limit.x (k + 1) - 3 * Limit.x k ≤ 1 / (2 * Limit.x k) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + Limit.x k ^ 2 by positivity)
  have hs0 : Limit.x k ≤ √(1 + Limit.x k ^ 2) := by nlinarith [Real.sqrt_nonneg (1 + Limit.x k ^ 2)]
  rw [x_succ, le_div_iff₀ (by positivity)]
  nlinarith

lemma x_one : Limit.x 1 = 1 := by
  simp [Limit.x]

/-- `x (k + j) ≥ 3ʲ x k`. -/
lemma three_pow_mul_le_x (k j : ℕ) : (3 : ℝ) ^ j * Limit.x k ≤ Limit.x (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← add_assoc]
    nlinarith [(x_succ_bounds (k + j)).1]

/-- `x k / 3ᵏ` increases. -/
lemma x_div_mono : Monotone fun k => Limit.x k / (3 : ℝ) ^ k := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  nlinarith [(x_succ_bounds k).1, pow_pos (show (0 : ℝ) < 3 by norm_num) k]

/-- `x k ≤ (3ᵏ - 1) / 2`. -/
lemma x_le (k : ℕ) : Limit.x k ≤ ((3 : ℝ) ^ k - 1) / 2 := by
  induction k with
  | zero => simp [Limit.x]
  | succ k ih =>
    rw [pow_succ]
    linarith [(x_succ_bounds k).2]

lemma bddAbove_x : BddAbove (range fun k => Limit.x k / (3 : ℝ) ^ k) :=
  ⟨1 / 2, by
    rintro _ ⟨k, rfl⟩
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    rw [div_le_iff₀ h3]
    linarith [x_le k]⟩

/-- `x k / 3ᵏ` tends to `γ`. -/
lemma tendsto_x : Tendsto (fun k => Limit.x k / (3 : ℝ) ^ k) atTop (𝓝 Limit.γ) :=
  tendsto_atTop_ciSup x_div_mono bddAbove_x

lemma le_γ (k : ℕ) : Limit.x k / (3 : ℝ) ^ k ≤ Limit.γ :=
  le_ciSup bddAbove_x k

lemma γ_pos : 0 < Limit.γ :=
  lt_of_lt_of_le (by rw [x_one]; norm_num) (le_γ 1)

/-- **`γ ≤ x k / 3ᵏ + 3 / (16 · 3ᵏ x k)`** for `k ≥ 1`.

Proof steps:
* The increment `x (k + j + 1) / 3ᵏ⁺ʲ⁺¹ - x (k + j) / 3ᵏ⁺ʲ` is at most
  `1 / (2 x (k + j) 3ᵏ⁺ʲ⁺¹) ≤ 1 / (6 x k 3ᵏ 9ʲ)`, as `x (k + j) ≥ 3ʲ x k`.
* These sum to `3 / (16 · 3ᵏ x k) (1 - 1 / 9ʲ)`. -/
lemma γ_le {k : ℕ} (hk : 1 ≤ k) :
    Limit.γ ≤ Limit.x k / (3 : ℝ) ^ k + 3 / (16 * 3 ^ k * Limit.x k) := by
  have hxk : 0 < Limit.x k := by
    have := x_div_mono hk
    simp only [x_one] at this
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    by_contra hc
    rw [not_lt] at hc
    have : Limit.x k / 3 ^ k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc h3.le
    norm_num at *
    linarith
  have hstep : ∀ j : ℕ, Limit.x (k + j) / (3 : ℝ) ^ (k + j) ≤
      Limit.x k / 3 ^ k + 3 / (16 * 3 ^ k * Limit.x k) * (1 - 1 / 9 ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h3 : (0 : ℝ) < 3 ^ k := by positivity
      have h9 : (0 : ℝ) < 9 ^ j := by positivity
      have hlow := three_pow_mul_le_x k j
      have hpos : 0 < Limit.x (k + j) := lt_of_lt_of_le (by positivity) hlow
      have hinc := x_succ_sub_le hpos
      have hinc' : Limit.x (k + j + 1) / (3 : ℝ) ^ (k + j + 1) - Limit.x (k + j) / 3 ^ (k + j) ≤
          1 / (6 * Limit.x k * 3 ^ k * 9 ^ j) := by
        have e : Limit.x (k + j + 1) / (3 : ℝ) ^ (k + j + 1) - Limit.x (k + j) / 3 ^ (k + j) =
            (Limit.x (k + j + 1) - 3 * Limit.x (k + j)) / 3 ^ (k + j + 1) := by
          rw [pow_succ]
          field_simp
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (Limit.x (k + j + 1) - 3 * Limit.x (k + j)) * (2 * Limit.x (k + j)) ≤ 1 := by
          rwa [le_div_iff₀ (by positivity)] at hinc
        have e9 : (9 : ℝ) ^ j = 3 ^ j * 3 ^ j := by
          rw [← mul_pow]
          norm_num
        have hd0 : 0 ≤ Limit.x (k + j + 1) - 3 * Limit.x (k + j) := by
          linarith [(x_succ_bounds (k + j)).1]
        have h2 : (Limit.x (k + j + 1) - 3 * Limit.x (k + j)) * (2 * (3 ^ j * Limit.x k)) ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left (by linarith [hlow]) hd0) h1
        have e3 : (Limit.x (k + j + 1) - 3 * Limit.x (k + j)) * (6 * Limit.x k * 3 ^ k * 9 ^ j) =
            (Limit.x (k + j + 1) - 3 * Limit.x (k + j)) * (2 * (3 ^ j * Limit.x k)) *
              3 ^ (k + j + 1) := by
          rw [e9, pow_add, pow_succ]
          ring
        rw [e3]
        have := mul_le_mul_of_nonneg_right h2
          (pow_pos (show (0 : ℝ) < 3 by norm_num) (k + j + 1)).le
        linarith
      have e2 : 3 / (16 * 3 ^ k * Limit.x k) * (1 - 1 / (9 : ℝ) ^ (j + 1)) =
          3 / (16 * 3 ^ k * Limit.x k) * (1 - 1 / 9 ^ j) + 1 / (6 * Limit.x k * 3 ^ k * 9 ^ j) := by
        rw [pow_succ]
        field_simp
        ring
      rw [← add_assoc, e2]
      linarith
  refine ciSup_le fun i => ?_
  have hpos : 0 ≤ 3 / (16 * 3 ^ k * Limit.x k) := by positivity
  rcases le_total i k with hik | hki
  · exact (x_div_mono hik).trans (by linarith)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hki
    refine (hstep j).trans ?_
    have : 0 ≤ 1 / (9 : ℝ) ^ j := by positivity
    nlinarith

end Nieuwland.HigherDimensions.Hypercube.Proof
