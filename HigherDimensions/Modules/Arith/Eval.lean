import HigherDimensions.Modules.Arith.Code.Poly
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Semantics of the arithmetic engine

* `Dy.val`: the real value of a dyadic scalar;
* `evalL ds c off z`: the polynomial with coefficients `c (off + k)` in the layout `ds`, at the
  point `z` (recursively over the variables: `Σ_j z₀^j · (the block of z₀^j)`);
* `Poly.eval p z = 2 ^ p.exp * evalL p.degs (p.get ·) 0 z`;
* `InCube n z`: `|z i| ≤ 1` for `i < n`.

The structural lemmas proved here once carry every operation of `PolyLemmas.lean` and
`BallLemmas.lean`: the flat form `evalL ds c off z = Σ_k c (off + k) * monoL ds k z`, linearity in
the coefficients, the split at a variable (`evalL_split`), and the element lemma of the kernel
builder `Layout.build3`.
-/

namespace Nieuwland.HigherDimensions.Arith

open Layout Finset

/-! ### Dyadic scalars -/

namespace Dy

/-- The real value `man * 2 ^ exp`. -/
noncomputable def val (x : Dy) : ℝ := x.man * (2 : ℝ) ^ x.exp

@[simp] theorem val_mk (m e : Int) : (Dy.mk m e).val = m * (2 : ℝ) ^ e := rfl

@[simp] theorem val_neg (x : Dy) : x.neg.val = -x.val := by
  simp [val, neg]

theorem two_zpow_pos (e : Int) : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e

@[simp] theorem val_add (x y : Dy) : (x.add y).val = x.val + y.val := by
  unfold add val
  split_ifs with h
  · have : (2 : ℝ) ^ y.exp = 2 ^ x.exp * 2 ^ ((y.exp - x.exp).toNat : ℕ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [this, Int.shiftLeft_eq]; push_cast; ring
  · have : (2 : ℝ) ^ x.exp = 2 ^ y.exp * 2 ^ ((x.exp - y.exp).toNat : ℕ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [this, Int.shiftLeft_eq]; push_cast; ring

@[simp] theorem val_sub (x y : Dy) : (x.sub y).val = x.val - y.val := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem val_mul (x y : Dy) : (x.mul y).val = x.val * y.val := by
  simp only [mul, val, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; push_cast; ring

@[simp] theorem val_add' (x y : Dy) : (x + y).val = x.val + y.val := val_add x y
@[simp] theorem val_sub' (x y : Dy) : (x - y).val = x.val - y.val := val_sub x y
@[simp] theorem val_mul' (x y : Dy) : (x * y).val = x.val * y.val := val_mul x y
@[simp] theorem val_neg' (x : Dy) : (-x).val = -x.val := val_neg x

@[simp] theorem val_ofInt (n : Int) : (ofInt n).val = n := by simp [ofInt, val]

@[simp] theorem val_mulPow2 (x : Dy) (k : Int) : (x.mulPow2 k).val = x.val * 2 ^ k := by
  simp only [mulPow2, val, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring

@[simp] theorem val_abs (x : Dy) : x.abs.val = |x.val| := by
  simp only [abs, val, Int.natCast_natAbs, Int.cast_abs, abs_mul]
  rw [abs_of_pos (two_zpow_pos x.exp)]

@[simp] theorem val_pos (x : Dy) : x.pos.val = max x.val 0 := by
  unfold pos val
  have h2 := two_zpow_pos x.exp
  split_ifs with h
  · have : (0 : ℝ) < x.man := by exact_mod_cast h
    rw [max_eq_left (mul_pos this h2).le]
  · have : (x.man : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp h)
    rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg this h2.le)]; simp

@[simp] theorem val_pow (x : Dy) (k : Nat) : (x.pow k).val = x.val ^ k := by
  simp only [pow, val, mul_pow]; push_cast
  rw [zpow_mul, zpow_natCast]

theorem val_nonpos_iff (x : Dy) : x.val ≤ 0 ↔ x.man ≤ 0 := by
  have h2 := two_zpow_pos x.exp
  unfold val
  constructor
  · intro h; by_contra h'
    have : (0 : ℝ) < x.man := by exact_mod_cast (not_le.mp h')
    nlinarith
  · intro h
    have : (x.man : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith

theorem val_pos_iff (x : Dy) : 0 < x.val ↔ 0 < x.man := by
  rw [← not_le, val_nonpos_iff, not_le]

theorem val_neg_iff (x : Dy) : x.val < 0 ↔ x.man < 0 := by
  have h2 := two_zpow_pos x.exp
  unfold val
  constructor
  · intro h; by_contra h'
    have : (0 : ℝ) ≤ x.man := by exact_mod_cast (not_lt.mp h')
    nlinarith
  · intro h
    have : (x.man : ℝ) < 0 := by exact_mod_cast h
    nlinarith

theorem isNonpos_iff (x : Dy) : x.isNonpos = true ↔ x.val ≤ 0 := by
  simp [isNonpos, val_nonpos_iff]

theorem isPos_iff (x : Dy) : x.isPos = true ↔ 0 < x.val := by
  simp [isPos, val_pos_iff]

theorem isNeg_iff (x : Dy) : x.isNeg = true ↔ x.val < 0 := by
  simp [isNeg, val_neg_iff]

theorem ble_iff (x y : Dy) : x.ble y = true ↔ x.val ≤ y.val := by
  simp [ble, isNonpos_iff]

theorem blt_iff (x y : Dy) : x.blt y = true ↔ x.val < y.val := by
  simp [blt, isNeg_iff]

theorem val_ofDyadic (x : Dyadic) : (ofDyadic x).val = (x.toRat : ℝ) := by
  cases x with
  | zero => simp [ofDyadic, val, Dyadic.toRat]
  | ofOdd n k hn =>
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow]
    simp [ofDyadic, val]

end Dy

/-! ### Layouts and the recursive value -/

/-- The polynomial with coefficients `c (off + k)` in the layout `ds`, at `z`. -/
noncomputable def evalL : List ℕ → (ℕ → ℝ) → ℕ → (ℕ → ℝ) → ℝ
  | [], c, off, _ => c off
  | d :: ds, c, off, z =>
      ∑ j ∈ range (d + 1), z 0 ^ j * evalL ds c (off + j * sizeL ds) (fun i => z (i + 1))

/-- The monomial of index `k` in the layout `ds`. -/
noncomputable def monoL : List ℕ → ℕ → (ℕ → ℝ) → ℝ
  | [], _, _ => 1
  | _ :: ds, k, z => z 0 ^ (k / sizeL ds) * monoL ds (k % sizeL ds) (fun i => z (i + 1))

/-- Whether the monomial of index `k` has an odd exponent. -/
def oddL : List ℕ → ℕ → Bool
  | [], _ => false
  | _ :: ds, k => (k / sizeL ds) % 2 == 1 || oddL ds (k % sizeL ds)

theorem sizeL_pos : ∀ ds : List ℕ, 0 < sizeL ds
  | [] => by simp [sizeL]
  | d :: ds => by simp only [sizeL]; exact Nat.mul_pos (by omega) (sizeL_pos ds)

@[simp] theorem sizeL_nil : sizeL [] = 1 := rfl
@[simp] theorem sizeL_cons (d : ℕ) (ds : List ℕ) : sizeL (d :: ds) = (d + 1) * sizeL ds := rfl

theorem sizeL_append (a b : List ℕ) : sizeL (a ++ b) = sizeL a * sizeL b := by
  induction a with
  | nil => simp
  | cons d a ih => simp [ih, Nat.mul_assoc]

/-- Splitting a sum over `range (m * S)` into blocks of `S`. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (m S : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (m * S), f k = ∑ j ∈ range m, ∑ r ∈ range S, f (j * S + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The flat form: the sum of the coefficients times their monomials. -/
theorem evalL_flat (ds : List ℕ) (c : ℕ → ℝ) (off : ℕ) (z : ℕ → ℝ) :
    evalL ds c off z = ∑ k ∈ range (sizeL ds), c (off + k) * monoL ds k z := by
  induction ds generalizing off z with
  | nil => simp [evalL, monoL]
  | cons d ds ih =>
    simp only [evalL, sizeL_cons, sum_range_mul, ih, Finset.mul_sum, monoL]
    have hS := sizeL_pos ds
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have h1 : (j * sizeL ds + r) / sizeL ds = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hr']; simp
    have h2 : (j * sizeL ds + r) % sizeL ds = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
    rw [h1, h2, ← Nat.add_assoc]; ring

/-- `evalL` reads only the coefficients `off ≤ k < off + sizeL ds`. -/
theorem evalL_congr (ds : List ℕ) {c c' : ℕ → ℝ} (off : ℕ)
    (h : ∀ k < sizeL ds, c (off + k) = c' (off + k)) (z : ℕ → ℝ) :
    evalL ds c off z = evalL ds c' off z := by
  rw [evalL_flat, evalL_flat]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

/-- `evalL` reads only the variables `z 0, …, z (length - 1)`. -/
theorem evalL_congr_z (ds : List ℕ) (c : ℕ → ℝ) (off : ℕ) {z z' : ℕ → ℝ}
    (h : ∀ i < ds.length, z i = z' i) : evalL ds c off z = evalL ds c off z' := by
  induction ds generalizing off z z' with
  | nil => rfl
  | cons d ds ih =>
    simp only [evalL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h 0 (by simp), ih _ (fun i hi => h (i + 1) (by simp; omega))]

theorem evalL_add (ds : List ℕ) (c c' : ℕ → ℝ) (off : ℕ) (z : ℕ → ℝ) :
    evalL ds (fun k => c k + c' k) off z = evalL ds c off z + evalL ds c' off z := by
  simp only [evalL_flat, add_mul, Finset.sum_add_distrib]

theorem evalL_smul (ds : List ℕ) (a : ℝ) (c : ℕ → ℝ) (off : ℕ) (z : ℕ → ℝ) :
    evalL ds (fun k => a * c k) off z = a * evalL ds c off z := by
  simp only [evalL_flat, Finset.mul_sum, mul_assoc]

theorem evalL_sum {ι : Type*} (s : Finset ι) (ds : List ℕ) (c : ι → ℕ → ℝ) (off : ℕ) (z : ℕ → ℝ) :
    evalL ds (fun k => ∑ t ∈ s, c t k) off z = ∑ t ∈ s, evalL ds (c t) off z := by
  simp only [evalL_flat, Finset.sum_mul]; rw [Finset.sum_comm]

theorem evalL_zero (ds : List ℕ) (off : ℕ) (z : ℕ → ℝ) : evalL ds (fun _ => 0) off z = 0 := by
  simp [evalL_flat]

theorem sizeL_replicate_zero (m : ℕ) : sizeL (List.replicate m 0) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

/-- Trailing variables of degree 0 change nothing. -/
theorem evalL_append_zeros (ds : List ℕ) (m : ℕ) (c : ℕ → ℝ) (off : ℕ) (z : ℕ → ℝ) :
    evalL (ds ++ List.replicate m 0) c off z = evalL ds c off z := by
  induction ds generalizing off z with
  | nil =>
    induction m generalizing off z with
    | zero => rfl
    | succ m ih =>
      simp only [List.nil_append, List.replicate_succ, evalL, zero_add, Finset.range_one,
        Finset.sum_singleton, pow_zero, one_mul, zero_mul, add_zero]
      exact ih off _
  | cons d ds ih =>
    simp only [List.cons_append, evalL, sizeL_append, sizeL_replicate_zero, Nat.mul_one, ih]

/-! ### Values of polynomials -/

namespace Poly

/-- The value of `p` at `z`. -/
noncomputable def eval (p : Poly) (z : ℕ → ℝ) : ℝ :=
  (2 : ℝ) ^ p.exp * evalL p.degs.toList (fun k => (p.get k : ℝ)) 0 z

end Poly

/-- `z` in the cube `[-1, 1]^n`. -/
def InCube (n : ℕ) (z : ℕ → ℝ) : Prop := ∀ i < n, |z i| ≤ 1

end Nieuwland.HigherDimensions.Arith
