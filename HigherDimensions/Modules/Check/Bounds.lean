import HigherDimensions.Modules.Check.Cells
import Mathlib.Algebra.BigOperators.Fin

/-!
# The checker's polynomial steps, as real statements

- `eval_lin`, `eval_mulW`, `eval_constOf`: linear combinations and weight products;
- `eval_divideOut`: `p = Π_r z_r^{k_r} · divideOut p` over the radius variables, so the sign of
  `divideOut p` gives the sign of `p` where the radius variables are nonnegative (`≤ 0`,
  `divideOut_nonpos`) or positive (`> 0`, `divideOut_pos`);
- `nonposOn_sound`, `negOn_sound`: the bounds hold at every local point of the cell.
-/

namespace Nieuwland.HigherDimensions.Check

open Arith Charts Finset

/-! ## Linear combinations -/

/-- `Poly.lin` of a list of terms, as a sum. -/
theorem eval_lin (terms : List (Dy × Poly)) (y : ℕ → ℝ) :
    (Poly.lin terms.toArray).eval y = (terms.map fun t => t.1.val * t.2.eval y).sum := by
  rw [Poly.eval_lin]
  exact Fin.sum_univ_fun_getElem terms fun t => t.1.val * t.2.eval y

theorem eval_constOf {p : Poly} {c : Dy} (h : constOf p = some c) (y : ℕ → ℝ) :
    p.eval y = c.val := by
  unfold constOf at h
  split_ifs at h with hs
  cases h
  exact Poly.eval_of_size_eq_one p (by simpa using hs) y

theorem eval_mulW (mu x : Poly) (y : ℕ → ℝ) : (mulW mu x).eval y = mu.eval y * x.eval y := by
  unfold mulW
  split
  · next c hc => rw [Poly.eval_scale, eval_constOf hc]
  · exact Poly.eval_mul' mu x y

/-! ## Divisions by the radius variables -/

theorem eval_divVar (p : Poly) (i : ℕ) (y : ℕ → ℝ) :
    p.eval y = y i ^ (divVar p i).2 * (divVar p i).1.eval y := by
  dsimp only [divVar]
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Poly.eval_dropBelow p i _ h.2 y
  · simp

/-- The powers taken out are those of radius variables. -/
def PowersOf (rad : Array Bool) (ks : Array ℕ) : Prop :=
  ∀ i, 0 < ks.getD i 0 → rad.getD i false = true

/-- **The division by radius variables**: `p = (Π_{i < 6} y_i ^ k_i) · divideOut p` with `k` the
powers taken out, all of radius variables. -/
theorem eval_divideOut (rad : Array Bool) (p : Poly) (y : ℕ → ℝ) :
    PowersOf rad (divideOutK rad p).2 ∧
    p.eval y = (∏ i ∈ range 6, y i ^ (divideOutK rad p).2.getD i 0) *
      (divideOut rad p).eval y := by
  unfold divideOut divideOutK
  refine fold_invariant (fun n (acc : Poly × Array ℕ) => acc.2.size = n ∧ PowersOf rad acc.2 ∧
      p.eval y = (∏ i ∈ range n, y i ^ acc.2.getD i 0) * acc.1.eval y) 6 _ (p, #[])
    ⟨rfl, fun i h => by simp at h, by simp⟩ (fun i hi acc ⟨hs, hpw, he⟩ => ?_) |>.2
  have hget : ∀ (k : ℕ) (j : ℕ), j < i → (acc.2.push k).getD j 0 = acc.2.getD j 0 := by
    intro k j hj
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hs, hj.ne]
  have hlast : ∀ k : ℕ, (acc.2.push k).getD i 0 = k := by
    intro k
    rw [← hs]
    simp [Array.getD_eq_getD_getElem?]
  have hpush : ∀ k : ℕ, (k = 0 ∨ rad.getD i false = true) → PowersOf rad (acc.2.push k) := by
    intro k hk j hj
    rcases lt_trichotomy j i with h | h | h
    · rw [hget k j h] at hj
      exact hpw j hj
    · subst h
      rw [hlast] at hj
      rcases hk with hk | hk
      · omega
      · exact hk
    · have : (acc.2.push k).getD j 0 = 0 := by
        simp [Array.getD_eq_getD_getElem?, hs, show ¬ j < i + 1 from by omega]
      omega
  have hprod : ∀ k : ℕ, ∏ j ∈ range (i + 1), y j ^ (acc.2.push k).getD j 0 =
      (∏ j ∈ range i, y j ^ acc.2.getD j 0) * y i ^ k := by
    intro k
    rw [prod_range_succ, hlast]
    congr 1
    exact prod_congr rfl fun j hj => by rw [hget k j (mem_range.mp hj)]
  split_ifs with hr
  · refine ⟨by simp [hs], hpush _ (Or.inr hr), ?_⟩
    simp only
    rw [hprod, he, eval_divVar acc.1 i y]
    ring
  · refine ⟨by simp [hs], hpush 0 (Or.inl rfl), ?_⟩
    rw [hprod, pow_zero, mul_one]
    exact he

/-- The radius variables are nonnegative at `y`. -/
def RadNonneg (rad : Array Bool) (y : ℕ → ℝ) : Prop := ∀ i, rad.getD i false = true → 0 ≤ y i

theorem prod_rad_nonneg {rad : Array Bool} {y : ℕ → ℝ} (hy : RadNonneg rad y) {ks : Array ℕ}
    (hk : PowersOf rad ks) : 0 ≤ ∏ i ∈ range 6, y i ^ ks.getD i 0 :=
  prod_nonneg fun i _ => by
    rcases Nat.eq_zero_or_pos (ks.getD i 0) with h | h
    · rw [h, pow_zero]; exact zero_le_one
    · exact pow_nonneg (hy i (hk i h)) _

theorem divideOut_nonpos {rad : Array Bool} {y : ℕ → ℝ} (hy : RadNonneg rad y) {p : Poly}
    (h : (divideOut rad p).eval y ≤ 0) : p.eval y ≤ 0 := by
  obtain ⟨hk, he⟩ := eval_divideOut rad p y
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (prod_rad_nonneg hy hk) h

theorem divideOut_pos {rad : Array Bool} {y : ℕ → ℝ} (hy : ∀ i, rad.getD i false = true → 0 < y i)
    {p : Poly} (h : 0 < (divideOut rad p).eval y) : 0 < p.eval y := by
  obtain ⟨hk, he⟩ := eval_divideOut rad p y
  rw [he]
  refine mul_pos (prod_pos fun i _ => ?_) h
  rcases Nat.eq_zero_or_pos ((divideOutK rad p).2.getD i 0) with h0 | h0
  · rw [h0, pow_zero]; exact zero_lt_one
  · exact pow_pos (hy i (hk i h0)) _

/-! ## Bounds on a cell -/

namespace Cell

variable (c : Cell)

/-- Cube coordinates for the radius variables of a local point: `y` is their image. -/
theorem exists_cube (rad : Array Bool) (hrad : ∀ i, 6 ≤ i → rad.getD i false = false)
    {y : ℕ → ℝ} (hy : c.InLocal rad y) :
    ∃ y' : ℕ → ℝ, (∀ i, |y' i| ≤ 1) ∧ (fun i => if i < 6 ∧ rad.getD i false = true then
      (c.mid i).val + (c.half i).val * y' i else y' i) = y := by
  classical
  let y' : ℕ → ℝ := fun i =>
    if i < 6 ∧ rad.getD i false = true then
      (if (c.half i).val = 0 then 0 else (y i - (c.mid i).val) / (c.half i).val)
    else y i
  refine ⟨y', fun i => ?_, ?_⟩
  · by_cases h : i < 6 ∧ rad.getD i false = true
    · obtain ⟨h1, h2⟩ := (hy i).1 h.2
      simp only [y', h, and_self, ↓reduceIte]
      split_ifs with h0
      · simp
      · have hpos : 0 < (c.half i).val := by
          rcases (show 0 ≤ (c.half i).val by rw [val_half]; linarith).eq_or_lt with h' | h'
          · exact absurd h'.symm h0
          · exact h'
        rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_sub_le_iff, val_mid, val_half]
        constructor <;> linarith
    · simp only [y', h, ↓reduceIte]
      by_cases hr : rad.getD i false = true
      · have hi : ¬ i < 6 := fun hi => h ⟨hi, hr⟩
        rw [hrad i (not_lt.mp hi)] at hr
        exact absurd hr Bool.false_ne_true
      · exact (hy i).2 (by simpa using hr)
  · funext i
    by_cases h : i < 6 ∧ rad.getD i false = true
    · simp only [y', h, and_self, ↓reduceIte]
      obtain ⟨h1, h2⟩ := (hy i).1 h.2
      split_ifs with h0
      · rw [val_half] at h0
        rw [val_mid, mul_zero, add_zero]
        linarith
      · have h' : (c.half i).val * ((y i - (c.mid i).val) / (c.half i).val) =
            y i - (c.mid i).val := by
          field_simp
        linarith
    · simp only [y', h, ↓reduceIte]

end Cell

/-! ## The bounds' soundness -/

/-- **`nonposOn` is sound**: `p ≤ 0` at every local point of the cell. -/
theorem nonposOn_sound {rad : Array Bool} {c : Cell} (hlo : c.RadLoNonneg rad)
    (hrad : ∀ i, 6 ≤ i → rad.getD i false = false) {p : Poly} (h : nonposOn rad c p = true)
    {y : ℕ → ℝ} (hy : c.InLocal rad y) : p.eval y ≤ 0 := by
  unfold nonposOn at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · refine (Poly.eval_le_crudeUpper p rad c.lo c.hi y (fun i _ hr => ⟨hlo i hr, (hy i).1 hr⟩)
      (fun i _ hr => (hy i).2 hr)).trans ((Dy.isNonpos_iff _).mp h)
  · obtain ⟨y', hy', rfl⟩ := c.exists_cube rad hrad hy
    have h1 := Poly.eval_le_upper (shiftSel (rad.getD · false) c p) y' (fun i _ => hy' i)
    rw [eval_shiftSel] at h1
    exact h1.trans ((Dy.isNonpos_iff _).mp h)

/-- **`negOn` is sound**: `p < 0` at every local point of the cell. -/
theorem negOn_sound {rad : Array Bool} {c : Cell} (hlo : c.RadLoNonneg rad)
    (hrad : ∀ i, 6 ≤ i → rad.getD i false = false) {p : Poly} (h : negOn rad c p = true)
    {y : ℕ → ℝ} (hy : c.InLocal rad y) : p.eval y < 0 := by
  unfold negOn at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (Poly.eval_le_crudeUpper p rad c.lo c.hi y (fun i _ hr => ⟨hlo i hr, (hy i).1 hr⟩)
      (fun i _ hr => (hy i).2 hr)).trans_lt ((Dy.isNeg_iff _).mp h)
  · obtain ⟨y', hy', rfl⟩ := c.exists_cube rad hrad hy
    have h1 := Poly.eval_le_upper (shiftSel (rad.getD · false) c p) y' (fun i _ => hy' i)
    rw [eval_shiftSel] at h1
    exact h1.trans_lt ((Dy.isNeg_iff _).mp h)

/-- The radius variables of a local point are nonnegative. -/
theorem Cell.InLocal.radNonneg {rad : Array Bool} {c : Cell} (hlo : c.RadLoNonneg rad)
    {y : ℕ → ℝ} (hy : c.InLocal rad y) : RadNonneg rad y :=
  fun i hr => (hlo i hr).trans ((hy i).1 hr).1

/-- `p ≤ 0` from `nonposOn` of its division by the radius variables. -/
theorem nonposOn_divideOut {rad : Array Bool} {c : Cell} (hlo : c.RadLoNonneg rad)
    (hrad : ∀ i, 6 ≤ i → rad.getD i false = false) {p : Poly}
    (h : nonposOn rad c (divideOut rad p) = true) {y : ℕ → ℝ} (hy : c.InLocal rad y) :
    p.eval y ≤ 0 :=
  divideOut_nonpos (hy.radNonneg hlo) (nonposOn_sound hlo hrad h hy)

/-- `0 < p` from `negOn` of `-p` divided by the radius variables, where they are positive. -/
theorem pos_of_negOn_divideOut {rad : Array Bool} {c : Cell} (hlo : c.RadLoNonneg rad)
    (hrad : ∀ i, 6 ≤ i → rad.getD i false = false) {p : Poly}
    (h : negOn rad c (-(divideOut rad p)) = true) {y : ℕ → ℝ} (hy : c.InLocal rad y)
    (hpos : ∀ i, rad.getD i false = true → 0 < y i) : 0 < p.eval y := by
  have h1 := negOn_sound hlo hrad h hy
  rw [Poly.eval_neg'] at h1
  exact divideOut_pos hpos (by linarith)

end Nieuwland.HigherDimensions.Check
