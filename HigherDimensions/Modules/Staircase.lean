import HigherDimensions.Modules.Rotations
import HigherDimensions.Modules.Shadows
import HigherDimensions.Modules.UnitBalls

/-!
# The staircase rotations

For every `n` there is a rotation `R` of `ℝⁿ⁺¹` under which every coordinate axis looks short:
the shadow `proj (R eₖ)` of every turned axis has `ℓ₁` length `screenLength R k < 1`
(`exists_mem_SO_screenLength_lt_one`). With such an `R` the cross-polytope and the hypercube fit
through themselves.

`R` is built one dimension at a time. From an orthogonal `R` of `ℝⁿ⁺¹`, whose last row `r` is
its view direction, `tiltUp c s R` is the orthogonal matrix of `ℝⁿ⁺²` that keeps `R`'s screen rows
(padded by `0`) and turns the plane of `(r, 0)` and the new axis `eₙ₊₁` by an angle `φ`
(`c = sin φ`, `s = cos φ`). Its rows are
* `(Rᵢ, 0)` for the screen rows `i < n` of `R`,
* `(c r, -s)`, the new screen row, and
* `(s r, c)`, the new view direction.

Each old axis `k` gains `c |r_k|` of screen length in the new screen row, and the new axis has
screen length `s < 1`. So the induction carries a budget `μ` for the later gains,
`screenLength R k + μ |r_k| < 1` for every `k` (`IsStaircase μ R`), and a step from budget `μ` to
budget `μ'` needs `c + μ' s ≤ μ` and `s + μ' c < 1` (`IsStaircase.step`). With the half-angle
tangent `t = tan (φ / 2)`, `c = 2t / (1 + t²)` and `s = (1 - t²) / (1 + t²)`, the step from budget
`5t / 2` to budget `t / 2` works for every `0 < t ≤ 1` (`IsStaircase.step_tan`). The
staircase starts from the identity of `ℝ¹` with budget `1 / 5` and takes `t = 2 / 5ⁿ⁺²` in the
step to `ℝⁿ⁺²`: the angles fall geometrically (ratio about `1 / 5`), as in the staircase
construction of `notes/hyperfit.md` (there the angles are `45° / 3ⁱ`).
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {d n : ℕ}

/-- The **screen length** of axis `k` under `R`: the `ℓ₁` length `∑_{i < d - 1} |R i k|` of the
shadow `proj (R eₖ)` of the turned axis `R eₖ`. -/
def screenLength (R : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) : ℝ :=
  l1 (proj fun i => R i k)

/-- In `ℝⁿ⁺¹` the screen rows are the rows `0, …, n - 1`. -/
lemma screenLength_succ (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin (n + 1)) :
    screenLength R k = ∑ i : Fin n, |R i.castSucc k| :=
  rfl

/-- The screen length depends only on the screen rows. -/
lemma screenLength_congr {R R' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : ∀ i : Fin n, R' i.castSucc = R i.castSucc) (k : Fin (n + 1)) :
    screenLength R' k = screenLength R k := by
  simp [screenLength_succ, h]

/-- The `ℓ₁` length of the shadow of the turned vertex `R (a eₖ)` is `|a|` times the screen length
of axis `k`. -/
lemma l1_proj_mulVec_single (R : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) (a : ℝ) :
    l1 (proj (R *ᵥ Pi.single k a)) = |a| * screenLength R k := by
  simp only [screenLength, l1, proj, Finset.mul_sum, ← abs_mul]
  congr 1
  funext i
  simp [mulVec_single, mul_comm]

/-- Lifting to the screen hyperplane keeps the `ℓ₁` norm. -/
@[simp]
lemma l1_lift (y : Fin n → ℝ) : l1 (lift n y) = l1 y := by
  simp [l1, Fin.sum_univ_castSucc]

/-- `(u, a) · (v, b) = u · v + a b`. -/
lemma snoc_dotProduct_snoc (u v : Fin n → ℝ) (a b : ℝ) :
    (Fin.snoc u a : Fin (n + 1) → ℝ) ⬝ᵥ Fin.snoc v b = u ⬝ᵥ v + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- **One step of the staircase**, from `ℝⁿ⁺¹` to `ℝⁿ⁺²`: the rows `(Rᵢ, 0)` (`i < n`),
`(c r, -s)` and `(s r, c)`, where `r` is the last row of `R`. For `c² + s² = 1` it is `R` on the
first `n + 1` coordinates followed by the turn of the last two coordinates with
`cos = s`, `sin = c`. -/
def tiltUp (c s : ℝ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of <| Fin.lastCases (Fin.snoc (s • R (Fin.last n)) c)
    (Fin.lastCases (Fin.snoc (c • R (Fin.last n)) (-s)) fun i => Fin.snoc (R i.castSucc) 0)

section tiltUp

variable (c s : ℝ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

@[simp]
lemma tiltUp_last : tiltUp c s R (Fin.last (n + 1)) = Fin.snoc (s • R (Fin.last n)) c := by
  funext j
  simp [tiltUp]

@[simp]
lemma tiltUp_castSucc_last :
    tiltUp c s R (Fin.last n).castSucc = Fin.snoc (c • R (Fin.last n)) (-s) := by
  funext j
  simp [tiltUp]

@[simp]
lemma tiltUp_castSucc_castSucc (i : Fin n) :
    tiltUp c s R i.castSucc.castSucc = Fin.snoc (R i.castSucc) 0 := by
  funext j
  simp [tiltUp]

/-- `tiltUp c s R` is orthogonal if `R` is and `c² + s² = 1`. -/
theorem tiltUp_mem_orthogonalGroup {c s : ℝ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R ∈ orthogonalGroup (Fin (n + 1)) ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tiltUp c s R ∈ orthogonalGroup (Fin (n + 2)) ℝ := by
  rw [mem_orthogonalGroup_iff_dotProduct] at hR ⊢
  have hrr : R (Fin.last n) ⬝ᵥ R (Fin.last n) = 1 := by simpa using hR (Fin.last n) (Fin.last n)
  have hir (i : Fin n) : R i.castSucc ⬝ᵥ R (Fin.last n) = 0 := by
    simpa [(Fin.castSucc_lt_last i).ne] using hR i.castSucc (Fin.last n)
  have hri (i : Fin n) : R (Fin.last n) ⬝ᵥ R i.castSucc = 0 := by
    simpa [(Fin.castSucc_lt_last i).ne'] using hR (Fin.last n) i.castSucc
  have hne₁ (j : Fin (n + 1)) : Fin.last (n + 1) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  have hne₂ (j : Fin n) : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [snoc_dotProduct_snoc, hrr]; linear_combination hcs
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [snoc_dotProduct_snoc, hrr, hne₁]
      | cast j => simp [snoc_dotProduct_snoc, hri, hne₁]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [snoc_dotProduct_snoc, hrr, Fin.castSucc_ne_last]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [snoc_dotProduct_snoc, hrr]; linear_combination hcs
        | cast j => simp [snoc_dotProduct_snoc, hri, hne₂]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [snoc_dotProduct_snoc, hir, Fin.castSucc_ne_last]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [snoc_dotProduct_snoc, hir, Fin.castSucc_ne_last]
        | cast j => simpa [snoc_dotProduct_snoc] using hR i.castSucc j.castSucc

/-- The old axes gain `|c| |r_k|` of screen length. -/
lemma screenLength_tiltUp_castSucc (k : Fin (n + 1)) :
    screenLength (tiltUp c s R) k.castSucc = screenLength R k + |c| * |R (Fin.last n) k| := by
  rw [screenLength_succ, screenLength_succ, Fin.sum_univ_castSucc]
  simp [abs_mul]

/-- The new axis has screen length `|s|`. -/
lemma screenLength_tiltUp_last : screenLength (tiltUp c s R) (Fin.last (n + 1)) = |s| := by
  rw [screenLength_succ, Fin.sum_univ_castSucc]
  simp

end tiltUp

/-- **The staircase invariant with budget `μ`**: `R` is orthogonal, and every axis `k` has screen
length below `1` with room `μ |r_k|` to spare, where `r` is the last row of `R`, the view
direction. -/
def IsStaircase (μ : ℝ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  R ∈ orthogonalGroup (Fin (n + 1)) ℝ ∧ ∀ k, screenLength R k + μ * |R (Fin.last n) k| < 1

/-- **The staircase step.** From budget `μ` to budget `μ'` with `c, s ≥ 0`, `c² + s² = 1`,
`c + μ' s ≤ μ` (the old axes) and `s + μ' c < 1` (the new axis). -/
theorem IsStaircase.step {μ μ' c s : ℝ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsStaircase μ R) (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (h₁ : c + μ' * s ≤ μ) (h₂ : s + μ' * c < 1) : IsStaircase μ' (tiltUp c s R) := by
  refine ⟨tiltUp_mem_orthogonalGroup h.1 hcs, fun k => ?_⟩
  induction k using Fin.lastCases with
  | last =>
    rw [screenLength_tiltUp_last, tiltUp_last, Fin.snoc_last, abs_of_nonneg hs,
      abs_of_nonneg hc]
    exact h₂
  | cast k =>
    rw [screenLength_tiltUp_castSucc, tiltUp_last, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul,
      abs_mul, abs_of_nonneg hc, abs_of_nonneg hs]
    have hk := h.2 k
    have hgain := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (R (Fin.last n) k))
    linarith

/-- **The staircase step with half-angle tangent `t`**, `0 < t ≤ 1`: the turn with
`c = 2t / (1 + t²)`, `s = (1 - t²) / (1 + t²)` takes budget `5t / 2` to budget `t / 2`. -/
theorem IsStaircase.step_tan {t : ℝ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsStaircase (5 * t / 2) R) (ht : 0 < t) (ht₁ : t ≤ 1) :
    IsStaircase (t / 2) (tiltUp (2 * t / (1 + t ^ 2)) ((1 - t ^ 2) / (1 + t ^ 2)) R) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht₁
  refine h.step (by positivity) (div_nonneg (by linarith) hpos.le) ?_ ?_ ?_
  · field_simp
    ring
  · rw [mul_div_assoc', ← add_div, div_le_iff₀ hpos]
    nlinarith [pow_pos ht 3]
  · rw [mul_div_assoc', ← add_div, div_lt_one hpos]
    nlinarith [pow_pos ht 2]

/-- **The staircase reaches every dimension**: an orthogonal `R` of `ℝⁿ⁺¹` with budget
`(1 / 5)ⁿ⁺¹`. It starts from the identity of `ℝ¹` and steps with `t = 2 (1 / 5)ⁿ⁺²`. -/
theorem exists_isStaircase (n : ℕ) :
    ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsStaircase ((1 / 5) ^ (n + 1)) R := by
  induction n with
  | zero =>
    refine ⟨1, one_mem _, fun k => ?_⟩
    obtain rfl : k = Fin.last 0 := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    simp [screenLength_succ]
    norm_num
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    have ht : (0 : ℝ) < 2 * (1 / 5) ^ (n + 2) := by positivity
    have ht₁ : 2 * (1 / 5 : ℝ) ^ (n + 2) ≤ 1 := by
      have : (1 / 5 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc 2 * (1 / 5 : ℝ) ^ (n + 2) = 2 / 25 * (1 / 5) ^ n := by ring
        _ ≤ 2 / 25 * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ ≤ 1 := by norm_num
    have hμ : (1 / 5 : ℝ) ^ (n + 1) = 5 * (2 * (1 / 5) ^ (n + 2)) / 2 := by ring
    have hμ' : (1 / 5 : ℝ) ^ (n + 1 + 1) = 2 * (1 / 5) ^ (n + 2) / 2 := by ring
    rw [hμ] at hR
    rw [hμ']
    exact ⟨_, hR.step_tan ht ht₁⟩

/-- **A rotation under which every axis looks short**: for every `n` a rotation `R` of `ℝⁿ⁺¹`
whose turned axes `R eₖ` all have shadows of `ℓ₁` length below `1`. The staircase
(`exists_isStaircase`), with its last row negated if needed (`exists_mem_SO_row_eq`). -/
theorem exists_mem_SO_screenLength_lt_one (n : ℕ) :
    ∃ R ∈ SO(n + 1), ∀ k, screenLength R k < 1 := by
  obtain ⟨R, hRo, hR⟩ := exists_isStaircase n
  obtain ⟨R', hR', hrows⟩ := exists_mem_SO_row_eq hRo (Fin.last n)
  refine ⟨R', hR', fun k => ?_⟩
  rw [screenLength_congr (fun i => hrows _ (Fin.castSucc_lt_last i).ne)]
  have := hR k
  have : 0 ≤ (1 / 5 : ℝ) ^ (n + 1) * |R (Fin.last n) k| := by positivity
  linarith

end Nieuwland.HigherDimensions
