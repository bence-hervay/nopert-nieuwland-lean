import HigherDimensions.Polytopes.Hypercube.Proof.Orbit

/-!
# `(staircaseScale n - 1) 9ⁿ⁺¹ → C`

Fix `0 < ε ≤ 1 / 4`, put `κ± = (1 ± ε) h / γ`, `s = κ± / 3ⁿ⁺¹` and `m = √(1 - s ^ 2)`, so that
`1 - m ^ 2 = s ^ 2` and `(1 / m - 1) 9ⁿ⁺² = 9 κ ^ 2 / (m (1 + m)) → (1 ± ε) ^ 2 C`
(`tendsto_scale_of`). For large `n`, with `J` fixed:

* **`κ₋`: the orbit stays low** (`orbit_good`), so `1 / m ≤ staircaseScale (n + 1)`
  (`le_staircaseScale`). Up to step `n - J` the orbit is at most `s x j ≤ s γ 3ʲ`
  (`orbit_bottom`, as `F m t ≤ 2 t + √(t ^ 2 + s ^ 2)`), which is `(1 - ε) h / 3ᴶ⁺¹`, below
  `(1 - ε / 2) a (J + 1)`. Then for `J` steps it stays below `a (J + 1 - l)` with a deficit that
  shrinks by at most `s / 2` per step (`orbit_top`, as `F m t ≤ P t + s ^ 2 / (2 t)` and `P` has
  slope at least `1`), so it ends below `a 1 - √2 s ≤ √2 m - 1`.
* **`κ₊`: no tails exist** (`no_tails`), so `staircaseScale (n + 1) ≤ 1 / m`
  (`staircaseScale_le`). Tails `v` with `F m (v j) ≤ v (j + 1)` have `P (v j) ≤ v (j + 1)`, so once
  above `a (J + 1)` at step `n - J` they would end above `a 1 = √2 - 1`. But they double at each
  step and `F m t ≥ (2 t + √(t ^ 2 + s ^ 2)) (1 - 2 t ^ 2 - s ^ 2)`, so at step `n - J` they are at
  least `s x (n - J) (1 - n s ^ 2 - 2 / 3 · a (J + 1) ^ 2)`, which is
  `(1 + ε) (1 - ε / 4) (1 - ε / 2) h / 3ᴶ⁺¹ > a (J + 1)`.
-/

open Filter Topology Finset

namespace Nieuwland.HigherDimensions.Hypercube.Proof

/-- `m = √(1 - s ^ 2)` for `0 < s ≤ 0.4`: `0.9 ≤ m < 1`, `1 - m ^ 2 = s ^ 2`, `1 - m ≤ s`. -/
lemma m_facts {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 0.4) :
    0.9 ≤ √(1 - s ^ 2) ∧ √(1 - s ^ 2) < 1 ∧ 1 - √(1 - s ^ 2) ^ 2 = s ^ 2 ∧
      1 - √(1 - s ^ 2) ≤ s := by
  have hq : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h2 := Real.sq_sqrt hq
  have h0 := Real.sqrt_nonneg (1 - s ^ 2)
  refine ⟨by nlinarith, by nlinarith, by linarith, by nlinarith⟩

lemma x_mono : Monotone Limit.x :=
  monotone_nat_of_le_succ fun k => by linarith [(x_succ_bounds k).1, x_nonneg k]

/-- **The bottom of the orbit**: for `0.9 ≤ m ≤ 1`, `s = √(1 - m ^ 2)` and `s x i ≤ 0.4143`, the
orbit has `0 ≤ orbit m j ≤ s x j` for `j ≤ i`, and `s ≤ orbit m j` for `1 ≤ j ≤ i`: induction
with `F m t ≤ 2 t + √(t ^ 2 + s ^ 2)` and `t ≤ F m t`. -/
lemma orbit_bottom {m : ℝ} {i : ℕ} (hm0 : 0.9 ≤ m) (hm : m ≤ 1)
    (hi : √(1 - m ^ 2) * Limit.x i ≤ 0.4143) :
    ∀ j ≤ i, 0 ≤ orbit m j ∧ orbit m j ≤ √(1 - m ^ 2) * Limit.x j ∧
      (1 ≤ j → √(1 - m ^ 2) ≤ orbit m j) := by
  have hq0 : 0 ≤ 1 - m ^ 2 := by nlinarith
  have hs2 := Real.sq_sqrt hq0
  have hs0 := Real.sqrt_nonneg (1 - m ^ 2)
  set s := √(1 - m ^ 2) with hs_def
  intro j
  induction j with
  | zero => exact fun _ => ⟨le_rfl, by simp [orbit, Limit.x], by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2⟩ := ih (by omega)
    have hxj : s * Limit.x j ≤ 0.4143 :=
      (mul_le_mul_of_nonneg_left (x_mono (by omega : j ≤ i)) hs0).trans hi
    have ht : orbit m j ≤ 0.4143 := h1.trans hxj
    rw [orbit_succ]
    have hself := le_F_self hm0 hm h0 ht
    refine ⟨h0.trans hself, ?_, fun _ => ?_⟩
    · refine (F_le hm h0).trans ?_
      have hx0 := x_nonneg j
      have hsq : √(orbit m j ^ 2 + (1 - m ^ 2)) ≤ s * √(1 + Limit.x j ^ 2) := by
        have h1' := Real.sq_sqrt (show 0 ≤ 1 + Limit.x j ^ 2 by positivity)
        rw [Real.sqrt_le_left (by positivity)]
        have : orbit m j ^ 2 ≤ (s * Limit.x j) ^ 2 := pow_le_pow_left₀ h0 h1 2
        nlinarith
      rw [x_succ]
      nlinarith
    · rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simp [orbit, F_zero, hs_def]
      · exact (h2 hj0).trans hself

/-- **The top of the orbit**: if `s = √(1 - m ^ 2) ≤ orbit m i ≤ a K - δ` with `K ≥ 1` and
`(K - 1) s / 2 ≤ δ`, then `s ≤ orbit m (i + l) ≤ a (K - l) - (δ - l s / 2)` for `l ≤ K - 1`.

Proof steps:
* With `t = orbit m (i + l) ≤ a (K - l) - δ'`, `δ' ≥ s / 2`: `F m t ≤ P t + s ^ 2 / (2 t) ≤
  P t + s / 2` (`F_le_P_add`), and `P t ≤ P (a (K - l)) - δ' = a (K - l - 1) - δ'`
  (`sub_le_P_sub`).
* `t ≤ F m t` keeps `s ≤ t`. -/
lemma orbit_top {m δ : ℝ} {i K : ℕ} (hm0 : 0.9 ≤ m) (hm : m ≤ 1) (hK : 1 ≤ K)
    (hs : √(1 - m ^ 2) ≤ orbit m i) (hs0 : 0 < √(1 - m ^ 2))
    (hti : orbit m i ≤ Limit.a K - δ) (hδ : (K - 1 : ℝ) * √(1 - m ^ 2) / 2 ≤ δ) :
    ∀ l ≤ K - 1, √(1 - m ^ 2) ≤ orbit m (i + l) ∧
      orbit m (i + l) ≤ Limit.a (K - l) - (δ - l * √(1 - m ^ 2) / 2) := by
  have hq0 : 0 ≤ 1 - m ^ 2 := by nlinarith
  have hs2 := Real.sq_sqrt hq0
  set s := √(1 - m ^ 2) with hs_def
  have hr := sqrt_two_bounds
  intro l
  induction l with
  | zero => exact fun _ => ⟨by simpa using hs, by simpa using hti⟩
  | succ l ih =>
    intro hl
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hKl : K - l = (K - (l + 1)) + 1 := by omega
    have hyA : Limit.a (K - l) ≤ 0.4143 := by
      rw [hKl]
      linarith [a_succ_le (K - (l + 1))]
    have hl' : ((l : ℝ) + 1) ≤ K - 1 := by
      have : l + 1 ≤ K - 1 := hl
      have : ((l + 1 : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub hK] at this
      linarith
    have hδl : s / 2 ≤ δ - l * s / 2 := by nlinarith
    set t := orbit m (i + l)
    have ht0 : 0 < t := hs0.trans_le h1
    have htA : t ≤ 0.4143 := by linarith
    have hstep : orbit m (i + (l + 1)) = F m t := by
      rw [← add_assoc, orbit_succ]
    have hFP := F_le_P_add (by linarith) hm ht0
    have hq : (1 - m ^ 2) / (2 * t) ≤ s / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hP := sub_le_P_sub ht0.le (show t ≤ Limit.a (K - l) by linarith) hyA
    rw [hKl, P_a_succ] at hP
    rw [hKl] at h2
    have hself := le_F_self hm0 hm ht0.le htA
    refine ⟨by rw [hstep]; linarith, ?_⟩
    rw [hstep]
    push_cast
    linarith

/-- **The orbit stays low** for `s = κ / 3ⁿ⁺¹`, `κ = (1 - ε) h / γ`, once `s γ 3ⁿ⁻ᴶ ≤
(1 - ε / 2) a (J + 1)` and `(J / 2 + √2) s ≤ ε / 2 · a (J + 1)`: with `m = √(1 - s ^ 2)`, the orbit
stays in `[0, 0.4143]` up to step `n`, and `1 + orbit m n ≤ √2 m`.

Proof steps:
* `s x j ≤ s γ 3ʲ ≤ (1 - ε / 2) a (J + 1)` for `j ≤ n - J` (`le_γ`), so `orbit_bottom` applies.
* `orbit_top` with `K = J + 1` and `δ = ε / 2 · a (J + 1)`, from step `n - J`.
* `orbit m n ≤ √2 - 1 - √2 s ≤ √2 m - 1`, as `1 - m ≤ s`. -/
lemma orbit_good {ε s : ℝ} {n J : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hJn : J + 1 ≤ n)
    (hs0 : 0 < s) (hs1 : s ≤ 0.4)
    (hsx : s * Limit.γ * 3 ^ (n - J) ≤ (1 - ε / 2) * Limit.a (J + 1))
    (hdef : (J / 2 + √2) * s ≤ ε / 2 * Limit.a (J + 1)) :
    (∀ j ≤ n, 0 ≤ orbit (√(1 - s ^ 2)) j ∧ orbit (√(1 - s ^ 2)) j ≤ 0.4143) ∧
      1 + orbit (√(1 - s ^ 2)) n ≤ √2 * √(1 - s ^ 2) := by
  obtain ⟨hm0, hm1, hq, hms⟩ := m_facts hs0 hs1
  set m := √(1 - s ^ 2) with hm_def
  have hsm : √(1 - m ^ 2) = s := by
    rw [hq]
    exact Real.sqrt_sq hs0.le
  have hr := sqrt_two_bounds
  have haJ := a_succ_le J
  have haJ0 := a_pos (J + 1)
  have hx : ∀ j ≤ n - J, s * Limit.x j ≤ (1 - ε / 2) * Limit.a (J + 1) := by
    intro j hj
    have h1 : Limit.x j ≤ Limit.γ * 3 ^ j := by
      have := le_γ j
      rwa [div_le_iff₀ (by positivity)] at this
    have h2 : (3 : ℝ) ^ j ≤ 3 ^ (n - J) := pow_le_pow_right₀ (by norm_num) hj
    have hγ := γ_pos
    calc s * Limit.x j ≤ s * (Limit.γ * 3 ^ (n - J)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hγ.le)) hs0.le
      _ = s * Limit.γ * 3 ^ (n - J) := by ring
      _ ≤ _ := hsx
  have hxA : s * Limit.x (n - J) ≤ 0.4143 := by
    have := hx (n - J) le_rfl
    nlinarith
  have hbot := orbit_bottom hm0 hm1.le (by rw [hsm]; exact hxA)
  rw [hsm] at hbot
  obtain ⟨-, hti, hsi⟩ := hbot (n - J) le_rfl
  have htop := orbit_top (K := J + 1) (δ := ε / 2 * Limit.a (J + 1)) hm0 hm1.le (by omega)
    (by rw [hsm]; exact hsi (by omega)) (by rw [hsm]; exact hs0)
    (by have := hx (n - J) le_rfl; linarith)
    (by rw [hsm]; push_cast; nlinarith)
  rw [hsm] at htop
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases le_total j (n - J) with hjJ | hjJ
    · obtain ⟨h0, h1, -⟩ := hbot j hjJ
      exact ⟨h0, h1.trans ((hx j hjJ).trans (by nlinarith))⟩
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hjJ
      obtain ⟨h1, h2⟩ := htop l (by omega)
      have hKl : J + 1 - l = (J - l) + 1 := by omega
      have := a_succ_le (J - l)
      rw [← hKl] at this
      refine ⟨hs0.le.trans h1, ?_⟩
      have hl : (l : ℝ) * s / 2 ≤ ε / 2 * Limit.a (J + 1) := by
        have : (l : ℝ) ≤ J := by exact_mod_cast (show l ≤ J by omega)
        nlinarith
      linarith
  · obtain ⟨-, h2⟩ := htop J le_rfl
    rw [show n - J + J = n by omega, show J + 1 - J = 1 by omega, a_one] at h2
    nlinarith

/-- One step of the lower bound for tails: if `s x Pr ≤ v` with `0 < Pr ≤ 1` and
`F m v ≤ v'`, where `1 - m ^ 2 = s ^ 2`, then `s (2 x + √(1 + x ^ 2)) (Pr - s ^ 2 - 2 v ^ 2) ≤ v'`.

Proof steps:
* `√(v ^ 2 + s ^ 2) ≥ Pr s √(1 + x ^ 2)`, squaring, as `v ≥ s x Pr` and `Pr ≤ 1`.
* `F m v ≥ (2 v + √(v ^ 2 + s ^ 2)) (1 - 2 v ^ 2 - s ^ 2)` (`le_F`), and
  `Pr (1 - e) ≥ Pr - e` for `e = s ^ 2 + 2 v ^ 2 ≥ 0`. -/
lemma tail_lower_step {m s x v v' Pr : ℝ} (hm0 : 0.9 ≤ m) (hm1 : m ≤ 1)
    (hq : 1 - m ^ 2 = s ^ 2) (hs0 : 0 < s) (hx0 : 0 ≤ x) (hv0 : 0 ≤ v) (hPr0 : 0 < Pr)
    (hPr1 : Pr ≤ 1) (ih : s * x * Pr ≤ v) (hF : F m v ≤ v')
    (hE0 : 0 ≤ 1 - 2 * v ^ 2 - s ^ 2) :
    s * (2 * x + √(1 + x ^ 2)) * (Pr - (s ^ 2 + 2 * v ^ 2)) ≤ v' := by
  have hE : Pr - (s ^ 2 + 2 * v ^ 2) ≤ Pr * (1 - 2 * v ^ 2 - s ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hPr1) (show 0 ≤ s ^ 2 + 2 * v ^ 2 by positivity)]
  have hr1 := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hroot : Pr * s * √(1 + x ^ 2) ≤ √(v ^ 2 + s ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hvx : (s * x * Pr) ^ 2 ≤ v ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hs0.le hx0) hPr0.le) ih 2
    have hPr2 : Pr ^ 2 ≤ 1 := by nlinarith
    calc (Pr * s * √(1 + x ^ 2)) ^ 2 = (s * x * Pr) ^ 2 + Pr ^ 2 * s ^ 2 := by
          rw [mul_pow, hr1]
          ring
      _ ≤ v ^ 2 + 1 * s ^ 2 := add_le_add hvx (mul_le_mul_of_nonneg_right hPr2 (sq_nonneg s))
      _ = v ^ 2 + s ^ 2 := by ring
  have hG : Pr * (s * (2 * x + √(1 + x ^ 2))) ≤ 2 * v + √(v ^ 2 + s ^ 2) := by
    calc Pr * (s * (2 * x + √(1 + x ^ 2))) = 2 * (s * x * Pr) + Pr * s * √(1 + x ^ 2) := by ring
      _ ≤ 2 * v + √(v ^ 2 + s ^ 2) := by linarith
  have hLF := le_F (by linarith) hm1 hv0
  rw [hq] at hLF
  have hsx : 0 ≤ s * (2 * x + √(1 + x ^ 2)) := by positivity
  calc s * (2 * x + √(1 + x ^ 2)) * (Pr - (s ^ 2 + 2 * v ^ 2))
      ≤ s * (2 * x + √(1 + x ^ 2)) * (Pr * (1 - 2 * v ^ 2 - s ^ 2)) :=
        mul_le_mul_of_nonneg_left hE hsx
    _ = Pr * (s * (2 * x + √(1 + x ^ 2))) * (1 - 2 * v ^ 2 - s ^ 2) := by ring
    _ ≤ (2 * v + √(v ^ 2 + s ^ 2)) * (1 - 2 * v ^ 2 - s ^ 2) :=
        mul_le_mul_of_nonneg_right hG hE0
    _ ≤ F m v := hLF
    _ ≤ v' := hF

/-- **The lower bound for tails**: if `v 0 = 0`, `0 ≤ v j ≤ 0.4143` for `j ≤ n` and
`F m (v j) ≤ v (j + 1)` for `j < n`, with `0.9 ≤ m ≤ 1` and `1 - m ^ 2 = s ^ 2`, then
`s x j (1 - j s ^ 2 - 2 ∑_{l < j} v l ^ 2) ≤ v j` for `j ≤ n` (`tail_lower_step`; a factor
`≤ 0` is trivial). -/
lemma tail_lower {m s : ℝ} {n : ℕ} (hm0 : 0.9 ≤ m) (hm1 : m ≤ 1) (hq : 1 - m ^ 2 = s ^ 2)
    (hs0 : 0 < s) {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : ∀ j ≤ n, 0 ≤ v j ∧ v j ≤ 0.4143)
    (hF : ∀ j < n, F m (v j) ≤ v (j + 1)) :
    ∀ j ≤ n, s * Limit.x j * (1 - j * s ^ 2 - 2 * ∑ l ∈ range j, v l ^ 2) ≤ v j := by
  intro j
  induction j with
  | zero => exact fun _ => by simp [hv0, Limit.x]
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    obtain ⟨hv0j, hvAj⟩ := hv j (by omega)
    have hvj1 := (hv (j + 1) hj).1
    have hx1 := x_nonneg (j + 1)
    have hS0 : 0 ≤ ∑ l ∈ range j, v l ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hjs : (0 : ℝ) ≤ j * s ^ 2 := by positivity
    rw [sum_range_succ]
    push_cast
    by_cases hneg : 1 - (j + 1) * s ^ 2 - 2 * (∑ l ∈ range j, v l ^ 2 + v j ^ 2) ≤ 0
    · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0.le hx1) hneg
      linarith
    rw [not_le] at hneg
    have e : 1 - ((j : ℝ) + 1) * s ^ 2 - 2 * (∑ l ∈ range j, v l ^ 2 + v j ^ 2) =
        (1 - j * s ^ 2 - 2 * ∑ l ∈ range j, v l ^ 2) - (s ^ 2 + 2 * v j ^ 2) := by
      ring
    rw [e] at hneg
    rw [e, x_succ]
    have hs2 := sq_nonneg s
    have hv2 := sq_nonneg (v j)
    exact tail_lower_step hm0 hm1 hq hs0 (x_nonneg j) hv0j (by linarith) (by linarith) ih
      (hF j (by omega)) (by linarith)

/-- Tails that at least double: `3 ∑_{l < j} v l ^ 2 ≤ v j ^ 2` for `j ≤ n`, when `v 0 = 0`,
`v j ≥ 0` and `2 v j ≤ v (j + 1)`. -/
lemma tail_sum {n : ℕ} {v : ℕ → ℝ} (hv0 : v 0 = 0) (hv : ∀ j ≤ n, 0 ≤ v j)
    (h2 : ∀ j < n, 2 * v j ≤ v (j + 1)) : ∀ j ≤ n, 3 * ∑ l ∈ range j, v l ^ 2 ≤ v j ^ 2 := by
  intro j
  induction j with
  | zero => exact fun _ => by simp [hv0]
  | succ j ih =>
    intro hj
    rw [sum_range_succ]
    have ih := ih (by omega)
    have h := h2 j (by omega)
    have h0 := hv j (by omega)
    nlinarith

/-- **Tails cross the levels `a k`**: if `P (v j) ≤ v (j + 1)` for `j < n`, `v j ≤ 0.4143` for
`j ≤ n`, and `v (n - J) > a (J + 1)` (`J < n`), then `v n > a 1` (`P_lt_P`, `P_a_succ`). -/
lemma tail_cross {n J : ℕ} (hJn : J + 1 ≤ n) {v : ℕ → ℝ} (hvA : ∀ j ≤ n, v j ≤ 0.4143)
    (hP : ∀ j < n, P (v j) ≤ v (j + 1)) (hc : Limit.a (J + 1) < v (n - J)) :
    Limit.a 1 < v n := by
  have key : ∀ l ≤ J, Limit.a (J + 1 - l) < v (n - J + l) := by
    intro l
    induction l with
    | zero => exact fun _ => by simpa using hc
    | succ l ih =>
      intro hl
      have ih := ih (by omega)
      have hlt := P_lt_P (a_pos _).le ih (hvA _ (by omega))
      rw [show J + 1 - l = (J - l) + 1 by omega, P_a_succ] at hlt
      rw [show J + 1 - (l + 1) = J - l by omega, show n - J + (l + 1) = n - J + l + 1 by omega]
      exact hlt.trans_le (hP _ (by omega))
  have h := key J le_rfl
  rwa [show J + 1 - J = 1 by omega, show n - J + J = n by omega] at h

/-- **No tails exist** for `s = κ / 3ⁿ⁺¹`, `κ = (1 + ε) h / γ`, once
`(1 + ε) (1 - ε / 4) a (J + 1) ≤ s x (n - J)` and `n s ^ 2 + 2 / 3 · a (J + 1) ^ 2 ≤ ε / 2`: no
sequence `v` has `v 0 = 0`, `0 ≤ v j ≤ √2 m - 1` for `j ≤ n` and `F m (v j) ≤ v (j + 1)` for
`j < n`, with `m = √(1 - s ^ 2)`.

Proof steps:
* `P (v j) ≤ v (j + 1)` (`P_le_F`), so `2 v j ≤ v (j + 1)` and `3 ∑_{l < j} v l ^ 2 ≤ v j ^ 2`
  (`tail_sum`).
* `v (n - J) ≤ a (J + 1)`: otherwise `v n > a 1 = √2 - 1` (`tail_cross`).
* `s x j (1 - j s ^ 2 - 2 ∑_{l < j} v l ^ 2) ≤ v j` (`tail_lower`); at `j = n - J` the factor is at
  least `1 - ε / 2`, and `(1 + ε) (1 - ε / 4) (1 - ε / 2) > 1`. -/
lemma no_tails {ε s : ℝ} {n J : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hJn : J + 1 ≤ n)
    (hs0 : 0 < s) (hs1 : s ≤ 0.4)
    (hsx : (1 + ε) * (1 - ε / 4) * Limit.a (J + 1) ≤ s * Limit.x (n - J))
    (hloss : (n : ℝ) * s ^ 2 + 2 / 3 * Limit.a (J + 1) ^ 2 ≤ ε / 2)
    (v : ℕ → ℝ) (hv0 : v 0 = 0)
    (hv : ∀ j ≤ n, 0 ≤ v j ∧ v j ≤ √2 * √(1 - s ^ 2) - 1)
    (hF : ∀ j < n, F (√(1 - s ^ 2)) (v j) ≤ v (j + 1)) : False := by
  obtain ⟨hm0, hm1, hq, -⟩ := m_facts hs0 hs1
  set m := √(1 - s ^ 2) with hm_def
  have hr := sqrt_two_bounds
  have hr0 := Real.sqrt_nonneg 2
  have hsqm : √2 * m ≤ √2 := mul_le_of_le_one_right hr0 hm1.le
  have hvA : ∀ j ≤ n, v j ≤ 0.4143 := fun j hj => by linarith [(hv j hj).2]
  have hP : ∀ j < n, P (v j) ≤ v (j + 1) := fun j hj =>
    (P_le_F hm0 hm1.le (hv j hj.le).1 (hvA j hj.le)).trans (hF j hj)
  have h2 : ∀ j < n, 2 * v j ≤ v (j + 1) := fun j hj =>
    (two_mul_le_P (hv j hj.le).1 (hvA j hj.le)).trans (hP j hj)
  have hcross : v (n - J) ≤ Limit.a (J + 1) := by
    by_contra hc
    have h := tail_cross hJn hvA hP (lt_of_not_ge hc)
    rw [a_one] at h
    linarith [(hv n le_rfl).2]
  have hi := tail_lower hm0 hm1.le hq hs0 hv0 (fun j hj => ⟨(hv j hj).1, hvA j hj⟩) hF
    (n - J) (by omega)
  have hS := tail_sum hv0 (fun j hj => (hv j hj).1) h2 (n - J) (by omega)
  have hvi0 := (hv (n - J) (by omega)).1
  have hvi2 : v (n - J) ^ 2 ≤ Limit.a (J + 1) ^ 2 := pow_le_pow_left₀ hvi0 hcross 2
  have hnJ : ((n - J : ℕ) : ℝ) * s ^ 2 ≤ n * s ^ 2 := by
    have : ((n - J : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n J
    exact mul_le_mul_of_nonneg_right this (sq_nonneg s)
  have hfac : 1 - ε / 2 ≤ 1 - ((n - J : ℕ) : ℝ) * s ^ 2 - 2 * ∑ l ∈ range (n - J), v l ^ 2 := by
    linarith
  have hsx0 : 0 ≤ s * Limit.x (n - J) := mul_nonneg hs0.le (x_nonneg _)
  have hlow' : s * Limit.x (n - J) * (1 - ε / 2) ≤ v (n - J) :=
    (mul_le_mul_of_nonneg_left hfac hsx0).trans hi
  have hpoly : 1 < (1 + ε) * (1 - ε / 4) * (1 - ε / 2) := by
    nlinarith [mul_pos hε (show (0 : ℝ) < 1 / 4 - 5 * ε / 8 by linarith), pow_pos hε 3]
  have ha := a_pos (J + 1)
  have h3 : (1 + ε) * (1 - ε / 4) * Limit.a (J + 1) * (1 - ε / 2) ≤ v (n - J) :=
    (mul_le_mul_of_nonneg_right hsx (by linarith)).trans hlow'
  have h4 : Limit.a (J + 1) < (1 + ε) * (1 - ε / 4) * Limit.a (J + 1) * (1 - ε / 2) := by
    have := mul_lt_mul_of_pos_left hpoly ha
    linarith
  linarith

/-- `κ / 3ⁿ⁺¹ → 0`. -/
lemma tendsto_s (κ : ℝ) : Tendsto (fun n : ℕ => κ / (3 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).comp (tendsto_add_atTop_nat 1))

/-- **The scale `1 / m` in the limit**: for `m = √(1 - (κ / 3ⁿ⁺¹) ^ 2)`,
`(1 / m - 1) 9ⁿ⁺² = 9 κ ^ 2 / (m (1 + m)) → 9 κ ^ 2 / 2`, as `1 - m ^ 2 = κ ^ 2 / 9ⁿ⁺¹` and
`m → 1`. -/
lemma tendsto_scale_of (κ : ℝ) :
    Tendsto (fun n : ℕ => (1 / √(1 - (κ / 3 ^ (n + 1)) ^ 2) - 1) * 9 ^ (n + 1 + 1)) atTop
      (𝓝 (9 * κ ^ 2 / 2)) := by
  have hs := tendsto_s κ
  have hm : Tendsto (fun n : ℕ => √(1 - (κ / 3 ^ (n + 1)) ^ 2)) atTop (𝓝 1) := by
    have := ((hs.pow 2).const_sub 1).sqrt
    simpa using this
  have hlim : Tendsto (fun n : ℕ => 9 * κ ^ 2 / (√(1 - (κ / 3 ^ (n + 1)) ^ 2) *
      (1 + √(1 - (κ / 3 ^ (n + 1)) ^ 2)))) atTop (𝓝 (9 * κ ^ 2 / (1 * (1 + 1)))) :=
    tendsto_const_nhds.div (hm.mul (tendsto_const_nhds.add hm)) (by norm_num)
  rw [show (9 * κ ^ 2 / (1 * (1 + 1)) : ℝ) = 9 * κ ^ 2 / 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hs.eventually (lt_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num))] with n h1 h2
  set t : ℝ := 3 ^ (n + 1) with ht
  have ht0 : 0 < t := by positivity
  set s := κ / t with hs_def
  have hq : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hm2 := Real.sq_sqrt hq
  set m := √(1 - s ^ 2) with hm_def
  have hm0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have h9 : (9 : ℝ) ^ (n + 1 + 1) = 9 * t ^ 2 := by
    rw [ht, ← pow_mul, pow_succ (9 : ℝ), show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  have hκ : κ = s * t := by
    rw [hs_def]
    field_simp
  rw [h9, hκ]
  have hm1 : 0 < 1 + m := by linarith
  have hsm : (s * t) ^ 2 = (1 - m ^ 2) * t ^ 2 := by
    rw [hm2]
    ring
  rw [div_eq_iff (by positivity), hsm]
  field_simp
  ring

/-- `a k → 0`, as `0 < a k ≤ 2 / 3ᵏ`. -/
lemma tendsto_a_zero : Tendsto (fun k => Limit.a k) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun k : ℕ => (2 : ℝ) / 3 ^ k) (fun k => (a_pos k).le) (fun k => ?_)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)))
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact three_pow_mul_a_le k

/-- **Eventually `1 / m ≤ staircaseScale (n + 1)`** for `m = √(1 - (κ / 3ⁿ⁺¹) ^ 2)`,
`κ = (1 - ε) h / γ`: `orbit_good` with `J` such that `(1 - ε) h < (1 - ε / 2) 3ᴶ⁺¹ a (J + 1)`
(`tendsto_a`), then `le_staircaseScale`. -/
lemma eventually_le_scale {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop,
      1 / √(1 - ((1 - ε) * Limit.h / Limit.γ / 3 ^ (n + 1)) ^ 2) ≤ staircaseScale (n + 1) := by
  have hh := h_pos
  have hγ := γ_pos
  have hε1 : 0 < 1 - ε := by linarith
  set κ := (1 - ε) * Limit.h / Limit.γ with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨J, hJ⟩ : ∃ J, (1 - ε) * Limit.h < (1 - ε / 2) * (3 ^ (J + 1) * Limit.a (J + 1)) := by
    have hlim := (tendsto_a.comp (tendsto_add_atTop_nat 1)).const_mul (1 - ε / 2)
    have hlt : (1 - ε) * Limit.h < (1 - ε / 2) * Limit.h := by nlinarith
    exact (hlim.eventually_const_lt hlt).exists
  have haJ := a_pos (J + 1)
  have hs := tendsto_s κ
  have hc : 0 < ε / 2 * Limit.a (J + 1) / (J / 2 + √2) := by positivity
  filter_upwards [hs.eventually (ge_mem_nhds (show (0 : ℝ) < 0.4 by norm_num)),
    hs.eventually (ge_mem_nhds hc), eventually_ge_atTop (J + 1)] with n h1 h2 h3
  have hs0 : 0 < κ / 3 ^ (n + 1) := by positivity
  have e : (3 : ℝ) ^ (n + 1) = 3 ^ (n - J) * 3 ^ (J + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h3J : (0 : ℝ) < 3 ^ (J + 1) := by positivity
  have h3n : (0 : ℝ) < 3 ^ (n - J) := by positivity
  have hsx : κ / 3 ^ (n + 1) * Limit.γ * 3 ^ (n - J) ≤ (1 - ε / 2) * Limit.a (J + 1) := by
    have key : κ / 3 ^ (n + 1) * Limit.γ * 3 ^ (n - J) = (1 - ε) * Limit.h / 3 ^ (J + 1) := by
      rw [e, hκ]
      field_simp
    rw [key, div_le_iff₀ h3J]
    linarith
  have hdef : (J / 2 + √2) * (κ / 3 ^ (n + 1)) ≤ ε / 2 * Limit.a (J + 1) := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at h2
  obtain ⟨horb, hlast⟩ := orbit_good hε hε' h3 hs0 h1 hsx hdef
  exact le_staircaseScale (m_facts hs0 h1).1 (m_facts hs0 h1).2.1 horb hlast

/-- `n (κ / 3ⁿ⁺¹) ^ 2 → 0`, as `n ≤ 3ⁿ⁺¹`. -/
lemma tendsto_n_s_sq (κ : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (κ / 3 ^ (n + 1)) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (tendsto_s (κ ^ 2))
  have hn : (n : ℝ) ≤ 3 ^ (n + 1) := by
    have h1 : n < 3 ^ n := Nat.lt_pow_self (by norm_num)
    have h2 : (n : ℝ) < 3 ^ n := by exact_mod_cast h1
    have h3 : (3 : ℝ) ^ n ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have ht : (0 : ℝ) < 3 ^ (n + 1) := by positivity
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) ht]
  nlinarith [sq_nonneg κ, mul_le_mul_of_nonneg_left hn (sq_nonneg κ)]

/-- **Eventually `staircaseScale (n + 1) ≤ 1 / m`** for `m = √(1 - (κ / 3ⁿ⁺¹) ^ 2)`,
`κ = (1 + ε) h / γ`: `no_tails` with `J` such that `2 / 3 · a (J + 1) ^ 2 < ε / 4`
(`tendsto_a_zero`), once `n s ^ 2 ≤ ε / 4` and `x (n - J) / 3ⁿ⁻ᴶ > (1 - ε / 4) γ` (`tendsto_x`),
then `staircaseScale_le`. -/
lemma eventually_scale_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop,
      staircaseScale (n + 1) ≤ 1 / √(1 - ((1 + ε) * Limit.h / Limit.γ / 3 ^ (n + 1)) ^ 2) := by
  have hh := h_pos
  have hγ := γ_pos
  set κ := (1 + ε) * Limit.h / Limit.γ with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨J, hJ⟩ : ∃ J, 2 / 3 * Limit.a (J + 1) ^ 2 < ε / 4 := by
    have hlim := ((tendsto_a_zero.comp (tendsto_add_atTop_nat 1)).pow 2).const_mul (2 / 3)
    have h0 : (2 / 3 : ℝ) * 0 ^ 2 < ε / 4 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    exact (hlim.eventually_lt_const h0).exists
  have hs := tendsto_s κ
  have hxl := tendsto_x.comp (tendsto_sub_atTop_nat J)
  have hγl : (1 - ε / 4) * Limit.γ < Limit.γ := by nlinarith
  filter_upwards [hs.eventually (ge_mem_nhds (show (0 : ℝ) < 0.4 by norm_num)),
    (tendsto_n_s_sq κ).eventually (ge_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)),
    hxl.eventually_const_lt hγl, eventually_ge_atTop (J + 1)] with n h1 h2 h3 h4
  have hs0 : 0 < κ / 3 ^ (n + 1) := by positivity
  obtain ⟨hm0, hm1, -, -⟩ := m_facts hs0 h1
  refine staircaseScale_le (by omega) hm0 hm1 fun v hv0 hv hF => ?_
  have e : (3 : ℝ) ^ (n + 1) = 3 ^ (n - J) * 3 ^ (J + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h3J : (0 : ℝ) < 3 ^ (J + 1) := by positivity
  have h3n : (0 : ℝ) < 3 ^ (n - J) := by positivity
  simp only [Function.comp] at h3
  have hle := le_h (J + 1)
  have hsx : (1 + ε) * (1 - ε / 4) * Limit.a (J + 1) ≤ κ / 3 ^ (n + 1) * Limit.x (n - J) := by
    have key : κ / 3 ^ (n + 1) * Limit.x (n - J) =
        (1 + ε) * Limit.h * (Limit.x (n - J) / 3 ^ (n - J)) / Limit.γ / 3 ^ (J + 1) := by
      rw [e, hκ]
      field_simp
    rw [key, le_div_iff₀ h3J, le_div_iff₀ hγ]
    have h5 : (1 - ε / 4) * Limit.γ * Limit.h ≤ Limit.x (n - J) / 3 ^ (n - J) * Limit.h :=
      mul_le_mul_of_nonneg_right h3.le hh.le
    have h6 : 0 ≤ (1 + ε) * (1 - ε / 4) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg h6 hγ.le)]
  exact no_tails hε hε' h4 hs0 h1 hsx (by linarith) v hv0 (fun j hj => hv j (by omega))
    (fun j hj => hF j (by omega))

/-- **`(staircaseScale n - 1) 9ⁿ⁺¹ → C`.**

Proof steps:
* For `0 < ε ≤ 1 / 4`, eventually `1 / m₋ ≤ staircaseScale (n + 1) ≤ 1 / m₊`, with
  `m± = √(1 - (κ± / 3ⁿ⁺¹) ^ 2)` and `κ± = (1 ∓ ε) h / γ` (`eventually_le_scale`,
  `eventually_scale_le`).
* `(1 / m± - 1) 9ⁿ⁺² → 9 κ± ^ 2 / 2 = (1 ∓ ε) ^ 2 C` (`tendsto_scale_of`).
* For `c < C` take `ε ≤ (C - c) / (4 C)`, and for `c > C` take `ε ≤ (c - C) / (6 C)`. -/
theorem tendsto_staircaseScale :
    Tendsto (fun n => (staircaseScale n - 1) * 9 ^ (n + 1)) atTop (𝓝 Limit.C) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hh := h_pos
  have hγ := γ_pos
  have hC : 0 < Limit.C := by
    unfold Limit.C
    positivity
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · set ε := min (1 / 4) ((Limit.C - c) / (4 * Limit.C)) with hε_def
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε' : ε ≤ 1 / 4 := min_le_left _ _
    have hε2 : ε ≤ (Limit.C - c) / (4 * Limit.C) := min_le_right _ _
    have hval : 9 * ((1 - ε) * Limit.h / Limit.γ) ^ 2 / 2 = (1 - ε) ^ 2 * Limit.C := by
      unfold Limit.C
      ring
    have hεC : ε * (4 * Limit.C) ≤ Limit.C - c := by
      rwa [le_div_iff₀ (by positivity)] at hε2
    have hlt : c < (1 - ε) ^ 2 * Limit.C := by nlinarith [sq_nonneg ε]
    have hg := tendsto_scale_of ((1 - ε) * Limit.h / Limit.γ)
    rw [hval] at hg
    filter_upwards [hg.eventually_const_lt hlt, eventually_le_scale hε hε'] with n h1 h2
    have h9 : (0 : ℝ) < 9 ^ (n + 1 + 1) := by positivity
    exact h1.trans_le (mul_le_mul_of_nonneg_right (by linarith) h9.le)
  · set ε := min (1 / 4) ((c - Limit.C) / (6 * Limit.C)) with hε_def
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε' : ε ≤ 1 / 4 := min_le_left _ _
    have hε2 : ε ≤ (c - Limit.C) / (6 * Limit.C) := min_le_right _ _
    have hval : 9 * ((1 + ε) * Limit.h / Limit.γ) ^ 2 / 2 = (1 + ε) ^ 2 * Limit.C := by
      unfold Limit.C
      ring
    have hεC : ε * (6 * Limit.C) ≤ c - Limit.C := by
      rwa [le_div_iff₀ (by positivity)] at hε2
    have hlt : (1 + ε) ^ 2 * Limit.C < c := by nlinarith [mul_pos hε hC]
    have hg := tendsto_scale_of ((1 + ε) * Limit.h / Limit.γ)
    rw [hval] at hg
    filter_upwards [hg.eventually_lt_const hlt, eventually_scale_le hε hε'] with n h1 h2
    have h9 : (0 : ℝ) < 9 ^ (n + 1 + 1) := by positivity
    exact (mul_le_mul_of_nonneg_right (by linarith) h9.le).trans_lt h1

end Nieuwland.HigherDimensions.Hypercube.Proof
