import HigherDimensions.Polytopes.Hypercube.Proof.Sequences

/-!
# A certificate for 100 decimals of `C`

`check N` runs `110` steps of integer enclosures of `x k` (in units of `2⁻³⁶⁰`) and of `a k` (in
units of `2⁻⁵⁶⁰`), checking each step with additions, multiplications and comparisons of natural
numbers, and then compares the resulting bounds of `C` with `N / 10¹⁰⁰` and `(N + 1) / 10¹⁰⁰`.
The kernel evaluates it (`decide +kernel`), and `check_sound` turns `check N = true` into
`N < 10¹⁰⁰ C < N + 1`.

The proposed enclosures come from Newton iterations (`sqrtIter`, `rootIter`); their correctness is
irrelevant, as only the checks enter `check_sound`:

* `x`: if `l / D ≤ x k` and `(l' - 2 l) ^ 2 ≤ D ^ 2 + l ^ 2`, then `l' / D ≤ x (k + 1)`; if
  `x k ≤ u / D`, `2 u ≤ u'` and `(u' - 2 u) ^ 2 ≥ D ^ 2 + u ^ 2`, then `x (k + 1) ≤ u' / D`.
* `a`: with `P y = y (3 - y ^ 2) / (1 + y ^ 2)` increasing on `[0, 0.4143]` and
  `P (a (k + 1)) = a k`, if `y ≤ 0.4143` and `P y ≤ a k` then `y ≤ a (k + 1)`, and if `P y ≥ a k`
  then `a (k + 1) ≤ y`.
* Then `x K / 3ᴷ ≤ γ ≤ x K / 3ᴷ + 3 / (16 · 3ᴷ x K)` and `3ᴷ a K ≤ h ≤ 3ᴷ a K (1 + a K ^ 2)`.
-/

open Filter Topology

namespace Nieuwland.HigherDimensions.Hypercube.Proof.Digits

/-- Newton's method for `⌊√n⌋` from the guess `g`, for at most `f` steps. -/
def sqrtIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, n, g =>
    let g' := (g + n / g) / 2
    if g' < g then sqrtIter f n g' else g

/-- The proposed enclosure of `x (k + 1)` from that of `x k`, in units of `1 / D`. -/
def xStep (D : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (2 * p.1 + sqrtIter 64 (D ^ 2 + p.1 ^ 2) (p.1 + D),
    2 * p.2 + sqrtIter 64 (D ^ 2 + p.2 ^ 2) (p.2 + D) + 1)

/-- The check of an `x` step `(l, u) → (l', u')`: `(l' - 2 l) ^ 2 ≤ D ^ 2 + l ^ 2`, and `2 u ≤ u'`
with `(u' - 2 u) ^ 2 ≥ D ^ 2 + u ^ 2`, written without subtraction. -/
def xOK (D : ℕ) (p q : ℕ × ℕ) : Bool :=
  q.1 ^ 2 + 3 * p.1 ^ 2 ≤ D ^ 2 + 4 * p.1 * q.1 && 2 * p.2 ≤ q.2 &&
    D ^ 2 + 4 * p.2 * q.2 ≤ q.2 ^ 2 + 3 * p.2 ^ 2

/-- Newton's method from below for the root `Y` of `Y (3 D ^ 2 - Y ^ 2) = A (D ^ 2 + Y ^ 2)`, from
the guess `y`, for at most `f` steps. -/
def rootIter : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, y => y
  | f + 1, D, A, y =>
    let q := (A * (D ^ 2 + y ^ 2) + y ^ 3 - 3 * D ^ 2 * y) / (3 * D ^ 2 - 3 * y ^ 2 - 2 * A * y)
    if 0 < q then rootIter f D A (y + q) else y

/-- The proposed enclosure of `a (k + 1)` from that of `a k`, in units of `1 / D`. -/
def aStep (D : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (rootIter 64 D p.1 (p.1 / 3), rootIter 64 D p.2 (p.2 / 3) + 2)

/-- The check of an `a` step `(l, u) → (l', u')`, with `y = l' / D` and `y = u' / D`:
`y ≤ 0.4143`, and `y (3 - y ^ 2) ≤ (l / D) (1 + y ^ 2)`, respectively
`y (3 - y ^ 2) ≥ (u / D) (1 + y ^ 2)`, written without subtraction. -/
def aOK (D : ℕ) (p q : ℕ × ℕ) : Bool :=
  3 * D ^ 2 * q.1 ≤ p.1 * (D ^ 2 + q.1 ^ 2) + q.1 ^ 3 && 10000 * q.1 ≤ 4143 * D &&
    p.2 * (D ^ 2 + q.2 ^ 2) + q.2 ^ 3 ≤ 3 * D ^ 2 * q.2 && 10000 * q.2 ≤ 4143 * D

/-- `n` checked steps from `p`: the last value, or `none` if a check fails. -/
def chain (step : ℕ × ℕ → ℕ × ℕ) (ok : ℕ × ℕ → ℕ × ℕ → Bool) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, p => some p
  | n + 1, p => if ok p (step p) then chain step ok n (step p) else none

/-- The final comparison from below: with `γ ≤ (16 XH XL + 3 Dx ^ 2) / (16 Dx 3ᴷ XL)` and
`h ≥ 3ᴷ AL / Da`, `C ≥ 9 / 2 (16 · 9ᴷ AL Dx XL / (Da (16 XH XL + 3 Dx ^ 2))) ^ 2 > N / 10¹⁰⁰`. -/
def lowerOK (N K Dx Da XL XH AL : ℕ) : Bool :=
  2 * N * Da ^ 2 * (16 * XH * XL + 3 * Dx ^ 2) ^ 2 < 9 * 10 ^ 100 * (16 * 9 ^ K * AL * Dx * XL) ^ 2

/-- The final comparison from above: with `γ ≥ XL / (Dx 3ᴷ)` and
`h ≤ 3ᴷ (AH / Da) (1 + (AH / Da) ^ 2)`,
`C ≤ 9 / 2 (9ᴷ AH (Da ^ 2 + AH ^ 2) Dx / (Da ^ 3 XL)) ^ 2 < (N + 1) / 10¹⁰⁰`. -/
def upperOK (N K Dx Da XL AH : ℕ) : Bool :=
  9 * 10 ^ 100 * (9 ^ K * AH * (Da ^ 2 + AH ^ 2) * Dx) ^ 2 < 2 * (N + 1) * (Da ^ 3 * XL) ^ 2

/-- The certificate for `N < 10¹⁰⁰ C < N + 1`: `110` steps of `x` in units of `2⁻³⁶⁰` from `x 0 = 0`
and of `a` in units of `2⁻⁵⁶⁰` from `a 0 = 1`, then the final comparisons. -/
def check (N : ℕ) : Bool :=
  match chain (xStep (2 ^ 360)) (xOK (2 ^ 360)) 110 (0, 0),
      chain (aStep (2 ^ 560)) (aOK (2 ^ 560)) 110 (2 ^ 560, 2 ^ 560) with
  | some (XL, XH), some (AL, AH) =>
    0 < XL && lowerOK N 110 (2 ^ 360) (2 ^ 560) XL XH AL &&
      upperOK N 110 (2 ^ 360) (2 ^ 560) XL AH
  | _, _ => false

/-- **Checked chains are sound**: if every checked step keeps the invariant `B`, so does the chain,
by induction on the number of steps. -/
lemma chain_sound {step : ℕ × ℕ → ℕ × ℕ} {ok : ℕ × ℕ → ℕ × ℕ → Bool} {B : ℕ → ℕ × ℕ → Prop}
    (hB : ∀ k p, B k p → ok p (step p) = true → B (k + 1) (step p)) :
    ∀ n k p q, chain step ok n p = some q → B k p → B (k + n) q := by
  intro n
  induction n with
  | zero =>
    intro k p q h hp
    simp only [chain, Option.some.injEq] at h
    subst h
    simpa using hp
  | succ n ih =>
    intro k p q h hp
    simp only [chain] at h
    split_ifs at h with hok
    have := ih (k + 1) (step p) q h (hB k p hp hok)
    rwa [show k + 1 + n = k + (n + 1) by omega] at this

/-- **An `x` step is sound**: with `t = l / D ≤ x k`, `(l' / D - 2 t) ^ 2 ≤ 1 + t ^ 2` gives
`l' / D ≤ 2 t + √(1 + t ^ 2) ≤ x (k + 1)`; with `x k ≤ s = u / D`, `0 ≤ u' / D - 2 s` and
`(u' / D - 2 s) ^ 2 ≥ 1 + s ^ 2` give `x (k + 1) ≤ 2 s + √(1 + s ^ 2) ≤ u' / D`. -/
lemma xOK_sound {D k : ℕ} (hD : 0 < D) {p q : ℕ × ℕ}
    (hp : (p.1 : ℝ) / D ≤ Limit.x k ∧ Limit.x k ≤ p.2 / D) (h : xOK D p q = true) :
    (q.1 : ℝ) / D ≤ Limit.x (k + 1) ∧ Limit.x (k + 1) ≤ q.2 / D := by
  simp only [xOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1' : ((q.1 : ℝ) / D - 2 * (p.1 / D)) ^ 2 ≤ 1 + ((p.1 : ℝ) / D) ^ 2 := by
    have : (q.1 : ℝ) ^ 2 + 3 * (p.1 : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 + 4 * p.1 * q.1 := by exact_mod_cast h1
    rw [div_sub' (by positivity), div_pow, div_pow, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have h3' : 1 + ((p.2 : ℝ) / D) ^ 2 ≤ ((q.2 : ℝ) / D - 2 * (p.2 / D)) ^ 2 := by
    have : (D : ℝ) ^ 2 + 4 * p.2 * q.2 ≤ (q.2 : ℝ) ^ 2 + 3 * (p.2 : ℝ) ^ 2 := by exact_mod_cast h3
    rw [div_sub' (by positivity), div_pow, div_pow, le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  have h2' : 0 ≤ (q.2 : ℝ) / D - 2 * (p.2 / D) := by
    have : (2 * p.2 : ℝ) ≤ q.2 := by exact_mod_cast h2
    rw [show (q.2 : ℝ) / D - 2 * (p.2 / D) = (q.2 - 2 * p.2) / D by ring]
    exact div_nonneg (by linarith) hD'.le
  have hx0 := x_nonneg k
  have ht0 : (0 : ℝ) ≤ p.1 / D := by positivity
  rw [x_succ]
  constructor
  · have hs : (q.1 : ℝ) / D - 2 * (p.1 / D) ≤ √(1 + Limit.x k ^ 2) := by
      refine (le_abs_self _).trans ((Real.abs_le_sqrt h1').trans (Real.sqrt_le_sqrt ?_))
      nlinarith [hp.1]
    linarith [hp.1]
  · have hs : √(1 + Limit.x k ^ 2) ≤ (q.2 : ℝ) / D - 2 * (p.2 / D) := by
      rw [Real.sqrt_le_left h2']
      nlinarith [hp.2]
    linarith [hp.2]

/-- **An `a` step is sound**: with `y = l' / D ≤ 0.4143` and `P y ≤ l / D ≤ a k = P (a (k + 1))`,
`a (k + 1) < y` would give `P (a (k + 1)) < P y` (`P_lt_P`); likewise with `y = u' / D`,
`P y ≥ u / D ≥ a k`, `y < a (k + 1)` would give `P y < a k`. -/
lemma aOK_sound {D k : ℕ} (hD : 0 < D) {p q : ℕ × ℕ}
    (hp : (p.1 : ℝ) / D ≤ Limit.a k ∧ Limit.a k ≤ p.2 / D) (h : aOK D p q = true) :
    (q.1 : ℝ) / D ≤ Limit.a (k + 1) ∧ Limit.a (k + 1) ≤ q.2 / D := by
  simp only [aOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hr := sqrt_two_bounds
  have ha := a_succ_le k
  have ha0 := a_pos (k + 1)
  have hP := P_a_succ k
  have hy : ∀ m : ℕ, 10000 * m ≤ 4143 * D → (m : ℝ) / D ≤ 0.4143 := fun m hm => by
    have : (10000 * m : ℝ) ≤ 4143 * D := by exact_mod_cast hm
    rw [div_le_iff₀ hD']
    linarith
  have hPy : ∀ m : ℕ, P ((m : ℝ) / D) = m * (3 * D ^ 2 - m ^ 2) / (D * (D ^ 2 + m ^ 2)) := by
    intro m
    unfold P
    field_simp
  constructor
  · by_contra hc
    rw [not_le] at hc
    have hlt := P_lt_P ha0.le hc (hy _ h2)
    have h1' : (3 * D ^ 2 * q.1 : ℝ) ≤ p.1 * (D ^ 2 + q.1 ^ 2) + q.1 ^ 3 := by exact_mod_cast h1
    have hle : P ((q.1 : ℝ) / D) ≤ p.1 / D := by
      rw [hPy, div_le_div_iff₀ (by positivity) hD']
      nlinarith
    linarith [hp.1]
  · by_contra hc
    rw [not_le] at hc
    have hlt := P_lt_P (by positivity) hc (by linarith)
    have h3' : (p.2 * (D ^ 2 + q.2 ^ 2) + q.2 ^ 3 : ℝ) ≤ 3 * D ^ 2 * q.2 := by exact_mod_cast h3
    have hle : (p.2 : ℝ) / D ≤ P ((q.2 : ℝ) / D) := by
      rw [hPy, div_le_div_iff₀ hD' (by positivity)]
      nlinarith
    linarith [hp.2]

/-- **The final comparison from below is sound**: `γ ≤ γ₊ = XH / (Dx 3ᴷ) + 3 Dx / (16 · 3ᴷ XL)`
(`γ_le`) and `h ≥ h₋ = 3ᴷ AL / Da` (`le_h`) give `h / γ ≥ h₋ / γ₊ = R / S` with
`R = 16 · 9ᴷ AL Dx XL` and `S = Da (16 XH XL + 3 Dx ^ 2)`, and `2 N S ^ 2 < 9 · 10¹⁰⁰ R ^ 2`. -/
lemma lowerOK_sound {N K Dx Da XL XH AL : ℕ} (hK : 1 ≤ K) (hDx : 0 < Dx) (hDa : 0 < Da)
    (hXL : 0 < XL) (hx : (XL : ℝ) / Dx ≤ Limit.x K ∧ Limit.x K ≤ XH / Dx)
    (ha : (AL : ℝ) / Da ≤ Limit.a K) (h : lowerOK N K Dx Da XL XH AL = true) :
    (N : ℝ) < 10 ^ 100 * Limit.C := by
  simp only [lowerOK, decide_eq_true_eq] at h
  have h' : (2 * N * Da ^ 2 * (16 * XH * XL + 3 * Dx ^ 2) ^ 2 : ℝ) <
      9 * 10 ^ 100 * (16 * 9 ^ K * AL * Dx * XL) ^ 2 := by exact_mod_cast h
  have hDx' : (0 : ℝ) < Dx := by exact_mod_cast hDx
  have hDa' : (0 : ℝ) < Da := by exact_mod_cast hDa
  have hXL' : (0 : ℝ) < XL := by exact_mod_cast hXL
  have h3 : (0 : ℝ) < 3 ^ K := by positivity
  have hxK : 0 < Limit.x K := lt_of_lt_of_le (by positivity) hx.1
  have hγ := γ_pos
  have hγhi : Limit.γ ≤ XH / Dx / 3 ^ K + 3 / (16 * 3 ^ K * (XL / Dx)) := by
    refine (γ_le hK).trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_right hx.2 h3.le
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hx.1 (by positivity))
  have hhlo : 3 ^ K * ((AL : ℝ) / Da) ≤ Limit.h :=
    (mul_le_mul_of_nonneg_left ha h3.le).trans (le_h K)
  have hρ : 3 ^ K * ((AL : ℝ) / Da) / (XH / Dx / 3 ^ K + 3 / (16 * 3 ^ K * (XL / Dx))) ≤
      Limit.h / Limit.γ :=
    div_le_div₀ h_pos.le hhlo hγ hγhi
  have e9 : (9 : ℝ) ^ K = 3 ^ K * 3 ^ K := by rw [← mul_pow]; norm_num
  have hS : (0 : ℝ) < Da * (16 * XH * XL + 3 * Dx ^ 2) := by positivity
  have he : 3 ^ K * ((AL : ℝ) / Da) / (XH / Dx / 3 ^ K + 3 / (16 * 3 ^ K * (XL / Dx))) =
      16 * 9 ^ K * AL * Dx * XL / (Da * (16 * XH * XL + 3 * Dx ^ 2)) := by
    rw [e9]
    field_simp
  rw [he] at hρ
  have hρ0 : (0 : ℝ) ≤ 16 * 9 ^ K * AL * Dx * XL / (Da * (16 * XH * XL + 3 * Dx ^ 2)) := by
    positivity
  have hsq := pow_le_pow_left₀ hρ0 hρ 2
  set R : ℝ := 16 * 9 ^ K * AL * Dx * XL with hR
  set S : ℝ := Da * (16 * XH * XL + 3 * Dx ^ 2) with hS_def
  have hval : 10 ^ 100 * (9 / 2 * (R / S) ^ 2) = 9 * 10 ^ 100 * R ^ 2 / (2 * S ^ 2) := by
    rw [div_pow]
    ring_nf
  have hN : (N : ℝ) < 10 ^ 100 * (9 / 2 * (R / S) ^ 2) := by
    rw [hval, lt_div_iff₀ (by positivity)]
    calc (N : ℝ) * (2 * S ^ 2) = 2 * N * Da ^ 2 * (16 * XH * XL + 3 * Dx ^ 2) ^ 2 := by
          rw [hS_def]
          ring
      _ < 9 * 10 ^ 100 * R ^ 2 := h'
  unfold Limit.C
  linarith

/-- **The final comparison from above is sound**: `γ ≥ γ₋ = XL / (Dx 3ᴷ)` (`le_γ`) and
`h ≤ h₊ = 3ᴷ (AH / Da) (1 + (AH / Da) ^ 2)` (`h_le`) give `h / γ ≤ h₊ / γ₋ = R / S` with
`R = 9ᴷ AH (Da ^ 2 + AH ^ 2) Dx` and `S = Da ^ 3 XL`, and `9 · 10¹⁰⁰ R ^ 2 < 2 (N + 1) S ^ 2`. -/
lemma upperOK_sound {N K Dx Da XL AH : ℕ} (hDx : 0 < Dx) (hDa : 0 < Da)
    (hXL : 0 < XL) (hx : (XL : ℝ) / Dx ≤ Limit.x K)
    (ha : Limit.a K ≤ AH / Da) (h : upperOK N K Dx Da XL AH = true) :
    10 ^ 100 * Limit.C < N + 1 := by
  simp only [upperOK, decide_eq_true_eq] at h
  have h' : (9 * 10 ^ 100 * (9 ^ K * AH * (Da ^ 2 + AH ^ 2) * Dx) ^ 2 : ℝ) <
      2 * (N + 1) * (Da ^ 3 * XL) ^ 2 := by exact_mod_cast h
  have hDx' : (0 : ℝ) < Dx := by exact_mod_cast hDx
  have hDa' : (0 : ℝ) < Da := by exact_mod_cast hDa
  have hXL' : (0 : ℝ) < XL := by exact_mod_cast hXL
  have h3 : (0 : ℝ) < 3 ^ K := by positivity
  have hγ := γ_pos
  have ha0 := (a_pos K).le
  have hγlo : (XL : ℝ) / Dx / 3 ^ K ≤ Limit.γ :=
    (div_le_div_of_nonneg_right hx h3.le).trans (le_γ K)
  have hAH : (0 : ℝ) ≤ AH / Da := ha0.trans ha
  have hhhi : Limit.h ≤ 3 ^ K * ((AH : ℝ) / Da) * (1 + ((AH : ℝ) / Da) ^ 2) := by
    refine (h_le K).trans ?_
    have := pow_le_pow_left₀ ha0 ha 2
    have h1 : 3 ^ K * Limit.a K ≤ 3 ^ K * ((AH : ℝ) / Da) := mul_le_mul_of_nonneg_left ha h3.le
    exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have hρ : Limit.h / Limit.γ ≤
      3 ^ K * ((AH : ℝ) / Da) * (1 + ((AH : ℝ) / Da) ^ 2) / ((XL : ℝ) / Dx / 3 ^ K) :=
    div_le_div₀ (by positivity) hhhi (by positivity) hγlo
  have e9 : (9 : ℝ) ^ K = 3 ^ K * 3 ^ K := by rw [← mul_pow]; norm_num
  have he : 3 ^ K * ((AH : ℝ) / Da) * (1 + ((AH : ℝ) / Da) ^ 2) / ((XL : ℝ) / Dx / 3 ^ K) =
      9 ^ K * AH * (Da ^ 2 + AH ^ 2) * Dx / (Da ^ 3 * XL) := by
    rw [e9]
    field_simp
  rw [he] at hρ
  have hsq := pow_le_pow_left₀ (div_nonneg h_pos.le hγ.le) hρ 2
  set R : ℝ := 9 ^ K * AH * (Da ^ 2 + AH ^ 2) * Dx with hR
  set S : ℝ := Da ^ 3 * XL with hS_def
  have hval : 10 ^ 100 * (9 / 2 * (R / S) ^ 2) = 9 * 10 ^ 100 * R ^ 2 / (2 * S ^ 2) := by
    rw [div_pow]
    ring
  have hN : 10 ^ 100 * (9 / 2 * (R / S) ^ 2) < N + 1 := by
    rw [hval, div_lt_iff₀ (by positivity)]
    linarith
  unfold Limit.C
  linarith

/-- **The certificate is sound**: `check N = true` gives `N < 10¹⁰⁰ C < N + 1`, by `chain_sound`
with `xOK_sound` from `x 0 = 0` and `aOK_sound` from `a 0 = 1`, then `lowerOK_sound` and
`upperOK_sound` at `K = 110`. -/
theorem check_sound {N : ℕ} (h : check N = true) :
    (N : ℝ) < 10 ^ 100 * Limit.C ∧ 10 ^ 100 * Limit.C < N + 1 := by
  unfold check at h
  split at h
  · rename_i XL XH AL AH hx ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hXL, hlo⟩, hhi⟩ := h
    have hDx : 0 < (2 ^ 360 : ℕ) := pow_pos (by norm_num) _
    have hDa : 0 < (2 ^ 560 : ℕ) := pow_pos (by norm_num) _
    generalize (2 ^ 360 : ℕ) = Dx at hDx hx hlo hhi
    generalize (2 ^ 560 : ℕ) = Da at hDa ha hlo hhi
    have hx0 : Limit.x 0 = 0 := rfl
    have ha0 : Limit.a 0 = 1 := rfl
    have hDa' : (Da : ℝ) / Da = 1 := div_self (by positivity)
    have bx := chain_sound
      (B := fun k p => (p.1 : ℝ) / Dx ≤ Limit.x k ∧ Limit.x k ≤ p.2 / Dx)
      (fun k p hp hok => xOK_sound hDx hp hok) 110 0 (0, 0) (XL, XH) hx
      (by simp only [hx0, Nat.cast_zero, zero_div, le_refl, and_self])
    have ba := chain_sound
      (B := fun k p => (p.1 : ℝ) / Da ≤ Limit.a k ∧ Limit.a k ≤ p.2 / Da)
      (fun k p hp hok => aOK_sound hDa hp hok) 110 0 (Da, Da) (AL, AH) ha
      (by simp only [ha0, hDa', le_refl, and_self])
    simp only [zero_add] at bx ba
    exact ⟨lowerOK_sound (by norm_num) hDx hDa hXL bx ba.1 hlo,
      upperOK_sound hDx hDa hXL bx.1 ba.2 hhi⟩
  · simp at h

end Nieuwland.HigherDimensions.Hypercube.Proof.Digits
