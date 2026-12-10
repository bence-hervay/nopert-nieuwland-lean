import HigherDimensions.Modules.Check.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# A witness's weights

`weights` turns a witness into the polynomials `μ_k` (one per vertex of the link's triangle) and
`E`. At every point (`weights_spec`):

- `Σ_k μ_k = E`: the corrections' `ζ_j` sum to zero, a fixed point's `λ` to one, and a segment's
  weights `-sg (κ₁ l_b + κ₂ l_c), sg κ₁ l_a, sg κ₂ l_a` to `E = κ₁ d₁ + κ₂ d₂`, with
  `d₁ = sg (l_a - l_b)` and `d₂ = sg (l_a - l_c)`;
- `E > 0` where the segment ends `d₁, d₂` are positive (`κ ≥ 0`, not both zero);
- `μ_k ≥ 0` where the weights are not checked (`nonneg = false`: a fixed point without
  corrections, whose `λ_k ≥ 0` are checked exactly).
-/

namespace Nieuwland.HigherDimensions.Check

open Arith Charts

variable {B : BodyTables} {M : Maps}

theorem val_eq_zero_of_man {x : Dy} (h : x.man = 0) : x.val = 0 := by
  simp [Dy.val, h]

theorem val_nonneg_of_man {x : Dy} (h : 0 ≤ x.man) : 0 ≤ x.val := by
  unfold Dy.val
  exact mul_nonneg (by exact_mod_cast h) (zpow_pos (by norm_num) _).le

theorem val_pos_of_man {x : Dy} (h : 0 < x.man) : 0 < x.val := by
  unfold Dy.val
  exact mul_pos (by exact_mod_cast h) (zpow_pos (by norm_num) _)

/-- The corrections sum to zero over the triangle's vertices. -/
theorem sum_corrW (M : Maps) (nz : List ((Dy × Dy × Dy) × ℕ))
    (hz : ∀ x ∈ nz, x.1.1.val + x.1.2.1.val + x.1.2.2.val = 0) (y : ℕ → ℝ) :
    (corrW M nz 0).eval y + (corrW M nz 1).eval y + (corrW M nz 2).eval y = 0 := by
  simp only [corrW, eval_lin, List.map_map]
  rw [← List.sum_map_add, ← List.sum_map_add]
  refine List.sum_eq_zero fun x hx => ?_
  simp only [List.mem_map, Function.comp] at hx
  obtain ⟨⟨z, j⟩, hm, rfl⟩ := hx
  have := hz _ hm
  simp only [pick3] at this ⊢
  linear_combination (M.corr.getD j 0).eval y * this

theorem eval_one (y : ℕ → ℝ) : (1 : Poly).eval y = 1 := by
  simpa using Poly.eval_ofNat 1 y

theorem getD_ofFn3 (f : Fin 3 → Poly) (k : ℕ) (hk : k < 3) :
    (Array.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  simp [Array.getD_eq_getD_getElem?, hk]

/-- **A fixed point's weights.** -/
theorem fixedWeights_spec (M : Maps) (l : Dy × Dy × Dy) (nz : List ((Dy × Dy × Dy) × ℕ))
    (hz : ∀ x ∈ nz, x.1.1.val + x.1.2.1.val + x.1.2.2.val = 0)
    (hl : l.1.val + l.2.1.val + l.2.2.val = 1) (hl0 : 0 ≤ l.1.val ∧ 0 ≤ l.2.1.val ∧ 0 ≤ l.2.2.val)
    (y : ℕ → ℝ) :
    let W := fixedWeights M l nz
    W.mu.size = 3 ∧
    (W.mu.getD 0 0).eval y + (W.mu.getD 1 0).eval y + (W.mu.getD 2 0).eval y = W.e.eval y ∧
    (W.nonneg = false → ∀ k < 3, 0 ≤ (W.mu.getD k 0).eval y) ∧
    ((∀ d ∈ W.ends, 0 < d.eval y) → 0 < W.e.eval y) := by
  intro W
  have hc := sum_corrW M nz hz y
  refine ⟨by simp [W, fixedWeights], ?_, ?_, ?_⟩
  · simp only [W, fixedWeights, getD_ofFn3 _ 0 (by norm_num), getD_ofFn3 _ 1 (by norm_num),
      getD_ofFn3 _ 2 (by norm_num)]
    split_ifs <;> simp [pick3, eval_one] <;> linarith
  · intro hn k hk
    simp only [W, fixedWeights] at hn ⊢
    rw [getD_ofFn3 _ k hk]
    simp only [hn, Bool.false_eq_true, ↓reduceIte, Poly.eval_const]
    interval_cases k <;> simp [pick3, hl0]
  · intro _
    simp [W, fixedWeights, eval_one]

/-- **A segment's weights.** -/
theorem segmentWeights_spec (M : Maps) (apex : ℕ) (ha : apex < 3) (sg k₁ k₂ : Dy)
    (la lb lc : Poly) (nz : List ((Dy × Dy × Dy) × ℕ))
    (hz : ∀ x ∈ nz, x.1.1.val + x.1.2.1.val + x.1.2.2.val = 0)
    (hk : 0 ≤ k₁.val ∧ 0 ≤ k₂.val ∧ (0 < k₁.val ∨ 0 < k₂.val)) (y : ℕ → ℝ) :
    let W := segmentWeights M apex (others apex).1 sg k₁ k₂ la lb lc nz
    W.mu.size = 3 ∧
    (W.mu.getD 0 0).eval y + (W.mu.getD 1 0).eval y + (W.mu.getD 2 0).eval y = W.e.eval y ∧
    (W.nonneg = false → ∀ k < 3, 0 ≤ (W.mu.getD k 0).eval y) ∧
    ((∀ d ∈ W.ends, 0 < d.eval y) → 0 < W.e.eval y) := by
  intro W
  have hc := sum_corrW M nz hz y
  refine ⟨by simp [W, segmentWeights], ?_, by simp [W, segmentWeights], ?_⟩
  · have hmu : ∀ k (hk : k < 3), (W.mu.getD k 0).eval y =
        (if k = apex then -(sg.val * (k₁.val * lb.eval y + k₂.val * lc.eval y))
          else if k = (others apex).1 then sg.val * k₁.val * la.eval y
          else sg.val * k₂.val * la.eval y) +
        (if (!nz.isEmpty) = true then (corrW M nz k).eval y * W.e.eval y else 0) := by
      intro k hk
      simp only [W, segmentWeights, getD_ofFn3 _ k hk]
      split_ifs <;> simp only [Poly.eval_add', Poly.eval_scale, Poly.eval_mul', Dy.val_neg,
        Dy.val_mul'] <;> ring
    have hE : W.e.eval y = k₁.val * (sg.val * (la.eval y - lb.eval y)) +
        k₂.val * (sg.val * (la.eval y - lc.eval y)) := by
      simp only [W, segmentWeights, Poly.eval_add', Poly.eval_scale, Poly.eval_sub']
    have hb : ∀ A I C : ℝ, ((if 0 = apex then A else if 0 = (others apex).1 then I else C) +
        (if 1 = apex then A else if 1 = (others apex).1 then I else C) +
        (if 2 = apex then A else if 2 = (others apex).1 then I else C)) = A + I + C := by
      intro A I C
      interval_cases apex <;> simp [others] <;> ring
    have hT : ((if (!nz.isEmpty) = true then (corrW M nz 0).eval y * W.e.eval y else 0) +
        (if (!nz.isEmpty) = true then (corrW M nz 1).eval y * W.e.eval y else 0) +
        (if (!nz.isEmpty) = true then (corrW M nz 2).eval y * W.e.eval y else 0)) = 0 := by
      split_ifs
      · linear_combination W.e.eval y * hc
      · ring
    rw [hmu 0 (by norm_num), hmu 1 (by norm_num), hmu 2 (by norm_num)]
    linear_combination hb (-(sg.val * (k₁.val * lb.eval y + k₂.val * lc.eval y)))
      (sg.val * k₁.val * la.eval y) (sg.val * k₂.val * la.eval y) + hT - hE
  · intro hd
    simp only [W, segmentWeights, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hd ⊢
    simp only [Poly.eval_add', Poly.eval_scale]
    obtain ⟨h1, h2⟩ := hd
    rw [Poly.eval_scale] at h1 h2
    rcases hk.2.2 with hk1 | hk2
    · nlinarith [mul_nonneg hk.2.1 h2.le]
    · nlinarith [mul_nonneg hk.1 h1.le]

/-- **The weights' sum, signs and denominator.** -/
theorem weights_spec {tri : ℕ × ℕ × ℕ} {w : Witness} {W : Weights}
    (h : weights B M tri w = some W) (y : ℕ → ℝ) :
    W.mu.size = 3 ∧
    (W.mu.getD 0 0).eval y + (W.mu.getD 1 0).eval y + (W.mu.getD 2 0).eval y = W.e.eval y ∧
    (W.nonneg = false → ∀ k < 3, 0 ≤ (W.mu.getD k 0).eval y) ∧
    ((∀ d ∈ W.ends, 0 < d.eval y) → 0 < W.e.eval y) := by
  dsimp only [weights] at h
  split_ifs at h with hz
  have hz' : ∀ x ∈ corrTerms w, x.1.1.val + x.1.2.1.val + x.1.2.2.val = 0 := by
    intro x hx
    have := List.all_eq_true.mp hz x hx
    simp only [beq_iff_eq] at this
    have := val_eq_zero_of_man this
    simpa using this
  split at h
  · rename_i l hb
    split_ifs at h with hl
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
    have hs := val_eq_zero_of_man h4
    have h1v : (1 : Dy).val = 1 := by
      rw [show (1 : Dy) = ⟨1, 0⟩ from rfl, Dy.val_mk]
      norm_num
    simp only [Dy.val_sub', Dy.val_add', h1v] at hs
    exact fixedWeights_spec M _ _ hz' (by linarith)
      ⟨val_nonneg_of_man h1, val_nonneg_of_man h2, val_nonneg_of_man h3⟩ y
  · rename_i normal apex sign kappa hb
    split_ifs at h with hs
    split at h
    · cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hs
      obtain ⟨⟨⟨⟨ha, -⟩, hk1⟩, hk2⟩, hk⟩ := hs
      exact segmentWeights_spec M apex ha _ _ _ _ _ _ _ hz'
        ⟨val_nonneg_of_man hk1, val_nonneg_of_man hk2,
          hk.imp val_pos_of_man val_pos_of_man⟩ y
    · cases h

end Nieuwland.HigherDimensions.Check
