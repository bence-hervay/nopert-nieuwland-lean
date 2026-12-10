import HigherDimensions.Modules.Arith.Code.Ball
import HigherDimensions.Modules.Arith.LayoutLemmas
import HigherDimensions.Modules.Arith.PolyLemmas
import HigherDimensions.Modules.Arith.Bounds
import HigherDimensions.Modules.Arith.Division
import Mathlib.Tactic.GCongr

/-!
# Fixed-point balls: words, enclosures, conversions and rounding

Soundness of `Code/Ball.lean`, part 1. A ball `b` *holds* `f` (`Ball.Holds`) when some real
coefficient vector `c` within `b.err * 2 ^ b.exp` (l1) of `b.mid * 2 ^ b.exp`, with
`Σ |mid_k| ≤ b.norm`, has `f = evalL b.degs c` (`Encl`). Here: the words (`Word.dec_enc`), the
enclosure, `ofPolyAt`/`ofPoly` (`ofPolyAt_holds`, `ofPoly_holds`), `coarsen` and `reduce`
(`coarsen_holds`, `reduce_holds`).
-/

/-! ## Words -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

namespace Word

theorem dec_enc (x : Int64) : dec (enc x) = x := by
  unfold dec enc
  rw [Nat.toUInt64, UInt64.ofNat_toNat, UInt64.add_sub_cancel, Int64.toInt64_toUInt64]

theorem dec_zero : dec zero = 0 := by decide

theorem toInt_bitvec (x : Int64) : x.toInt = x.toBitVec.toInt := (Int64.toInt_toBitVec x).symm

theorem toNat_toUInt64 (x : Int64) : x.toUInt64.toNat = x.toBitVec.toNat := rfl

theorem toNat_toUInt64_of_nonneg (x : Int64) (h : 0 ≤ x.toInt) :
    (x.toUInt64.toNat : Int) = x.toInt := by
  rw [toNat_toUInt64, toInt_bitvec, BitVec.toInt_eq_toNat_cond]
  rw [toInt_bitvec, BitVec.toInt_eq_toNat_cond] at h
  have := x.toBitVec.isLt
  split_ifs at h ⊢ with hc
  · rfl
  · omega

theorem toNat_toUInt64_neg_of_neg (x : Int64) (h : x.toInt < 0) :
    ((-x).toUInt64.toNat : Int) = -x.toInt := by
  rw [toNat_toUInt64, Int64.toBitVec_neg, toInt_bitvec, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_neg]
  rw [toInt_bitvec, BitVec.toInt_eq_toNat_cond] at h
  have := x.toBitVec.isLt
  split_ifs at h ⊢ with hc
  · omega
  · have h1 : x.toBitVec.toNat ≠ 0 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
    push_cast [Nat.sub_le_of_le_add (by omega : 2 ^ 64 ≤ 2 ^ 64 + x.toBitVec.toNat)]
    omega

theorem lt_zero_iff (x : Int64) : x < 0 ↔ x.toInt < 0 := by
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]

end Word

namespace Ball

/-- The midpoint coefficient of index `k`. -/
def midZ (b : Ball) (k : ℕ) : Int := (b.get k).toInt

theorem absW_eq (w : ℕ) : absW w = (Word.dec w).toInt.natAbs := by
  unfold absW
  dsimp only
  split_ifs with h
  · rw [Word.lt_zero_iff] at h
    have := Word.toNat_toUInt64_neg_of_neg (Word.dec w) h
    omega
  · rw [Word.lt_zero_iff] at h
    have := Word.toNat_toUInt64_of_nonneg (Word.dec w) (by omega)
    omega

theorem posW_eq (w : ℕ) : (posW w : Int) = max (Word.dec w).toInt 0 := by
  unfold posW
  dsimp only
  split_ifs with h
  · rw [Word.lt_zero_iff] at h; simp; omega
  · rw [Word.lt_zero_iff] at h
    rw [Word.toNat_toUInt64_of_nonneg _ (by omega)]; omega

theorem negW_eq (w : ℕ) : (negW w : Int) = max (-(Word.dec w).toInt) 0 := by
  unfold negW
  dsimp only
  split_ifs with h
  · rw [Word.lt_zero_iff] at h
    rw [Word.toNat_toUInt64_neg_of_neg _ h]; omega
  · rw [Word.lt_zero_iff] at h; simp; omega

theorem get_eq (b : Ball) (k : ℕ) : b.get k = Word.dec (b.mid.getD k Word.zero) := rfl

theorem absW_getD (b : Ball) (k : ℕ) : absW (b.mid.getD k Word.zero) = (b.midZ k).natAbs := by
  rw [absW_eq]; rfl

/-- `l1Loop` adds the absolute values. -/
theorem l1Loop_eq (mid : Array ℕ) : ∀ (n k acc : ℕ),
    l1Loop mid n k acc = acc + ∑ t ∈ range n, (Word.dec (mid.getD (k + t) Word.zero)).toInt.natAbs
  | 0, k, acc => by simp [l1Loop]
  | n + 1, k, acc => by
    rw [l1Loop, l1Loop_eq mid n (k + 1), Finset.sum_range_succ', absW_eq]
    simp only [Nat.add_zero]
    have : ∀ t, k + 1 + t = k + (t + 1) := fun t => by omega
    simp only [this]; ring

/-- The l1 norm of the words of `mid`, as midpoint coefficients. -/
theorem l1w_eq (b : Ball) (hs : b.mid.size = size b.degs) :
    l1w b.mid = ∑ k ∈ range (size b.degs), (b.midZ k).natAbs := by
  rw [l1w, l1Loop_eq, hs, Nat.zero_add]
  simp only [Nat.zero_add]; rfl

/-! ## Enclosures -/

/-- `b` encloses the real coefficients `c` (of the indices of its layout): the l1 norm of the
midpoint is at most `norm`, and `c` is within `err * 2 ^ exp` of `mid * 2 ^ exp` in the l1 norm. -/
def Encl (b : Ball) (c : ℕ → ℝ) : Prop :=
  (∑ k ∈ range (size b.degs), (b.midZ k).natAbs ≤ b.norm) ∧
    ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ) * 2 ^ b.exp - c k| ≤ b.err * 2 ^ b.exp

/-- `b` holds the function `f`: `f` is the polynomial of the layout `b.degs` with coefficients
that `b` encloses. -/
def Holds (b : Ball) (f : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, Encl b c ∧ ∀ z, f z = evalL b.degs.toList c 0 z

theorem Holds.congr {b : Ball} {f g : (ℕ → ℝ) → ℝ} (h : Holds b f) (hfg : ∀ z, f z = g z) :
    Holds b g := by
  obtain ⟨c, hc, hf⟩ := h
  exact ⟨c, hc, fun z => (hfg z).symm.trans (hf z)⟩

theorem abs_midZ_le_norm (b : Ball) {c : ℕ → ℝ} (h : Encl b c) (k : ℕ) (hk : k < size b.degs) :
    (b.midZ k).natAbs ≤ b.norm :=
  (Finset.single_le_sum (f := fun k => (b.midZ k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hk)).trans h.1

/-- The midpoint's value. -/
theorem eval_midPoly (b : Ball) (z : ℕ → ℝ) :
    (midPoly b).eval z = evalL b.degs.toList (fun k => (b.midZ k : ℝ) * 2 ^ b.exp) 0 z := by
  rw [Poly.eval_eq, evalA, ← evalL_smul]
  refine evalL_congr _ 0 (fun k _ => ?_) z
  simp only [midPoly, midZ, get, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rcases h : b.mid[k]? with _ | w <;> simp [h, Word.dec_zero, mul_comm]

/-- The value of an enclosed polynomial is within `err * 2 ^ exp` of the midpoint's when every
monomial is at most `M` in absolute value. -/
theorem abs_sub_midPoly_le (b : Ball) {c : ℕ → ℝ} (h : Encl b c) (z : ℕ → ℝ) (M : ℝ)
    (hM : ∀ k < size b.degs, |monoL b.degs.toList k z| ≤ M) :
    |evalL b.degs.toList c 0 z - (midPoly b).eval z| ≤ b.err * 2 ^ b.exp * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (sizeL_pos _))
  rw [eval_midPoly, evalL_flat, evalL_flat, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ range (sizeL b.degs.toList), (c (0 + k) * monoL b.degs.toList k z -
          (b.midZ (0 + k) : ℝ) * 2 ^ b.exp * monoL b.degs.toList k z)|
      ≤ ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ) * 2 ^ b.exp - c k| * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [Nat.zero_add, ← sub_mul, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hM k (Finset.mem_range.mp hk)) (abs_nonneg _)
    _ ≤ b.err * 2 ^ b.exp * M := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h.2 hM0

end Ball

end Nieuwland.HigherDimensions.Arith

/-! ## Conversions, `ofPoly`, rounding -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

namespace Word

theorem toInt_toInt64 (w : Int) (h1 : -2 ^ 63 ≤ w) (h2 : w < 2 ^ 63) : w.toInt64.toInt = w := by
  simp only [Int.toInt64, Int64.toInt_ofInt]
  exact Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)

theorem smod_toInt64 : ∀ s < 64, ((s.toInt64).toBitVec.smod 64).toNat = s := by
  decide +kernel

/-- An entry of a mapped array (`g` sends the default `d` to the default `e`). Stated for a
variable `g`: the kernel then never unfolds the words' arithmetic on symbolic arguments (closing
such goals by `simp` with `Option.getD_some` sent the kernel into deep recursion). -/
theorem getD_map {α β : Type} (a : Array α) (g : α → β) (k : ℕ) (d : α) (e : β) (hd : g d = e) :
    (a.map g).getD k e = g (a.getD k d) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rcases a[k]? with _ | x
  · exact hd.symm
  · rfl

theorem getD_modify_self {α : Type} (a : Array α) (k : ℕ) (f : α → α) (d : α)
    (hk : k < a.size) : (a.modify k f).getD k d = f (a.getD k d) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify, if_pos rfl,
    Array.getElem?_eq_getElem hk]
  rfl

theorem getD_modify_ne {α : Type} (a : Array α) (i k : ℕ) (f : α → α) (d : α) (h : i ≠ k) :
    (a.modify i f).getD k d = a.getD k d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify, if_neg h]

theorem enc_toInt64_zero : enc (Int.toInt64 0) = zero := by decide

theorem toInt_shiftRight (x : Int64) (s : ℕ) (hs : s < 64) :
    (x >>> s.toInt64).toInt = x.toInt >>> s := by
  rw [← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight, BitVec.sshiftRight', smod_toInt64 s hs,
    BitVec.toInt_sshiftRight, Int64.toInt_toBitVec]

end Word

/-- The value of an integer shifted right: the floor of the quotient. -/
theorem shiftRight_bounds (x : Int) (t : ℕ) :
    (x >>> t) * 2 ^ t ≤ x ∧ x < (x >>> t) * 2 ^ t + 2 ^ t := by
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  have hp : (0 : Int) < 2 ^ t := by positivity
  have h1 := Int.emod_add_ediv_mul x (2 ^ t)
  have h2 := Int.emod_nonneg x hp.ne'
  have h3 := Int.emod_lt_of_pos x hp
  constructor <;> linarith

/-- The real error of a floor shift: `x * 2 ^ (e - t)` is within one unit `2 ^ e` above
`(x >>> t) * 2 ^ e`. -/
theorem abs_shiftRight_sub_le (x : Int) (t : ℕ) (e : Int) :
    |((x >>> t : Int) : ℝ) * 2 ^ e - (x : ℝ) * 2 ^ (e - t)| ≤ 2 ^ e := by
  obtain ⟨h1, h2⟩ := shiftRight_bounds x t
  have hp : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have he : (2 : ℝ) ^ (e - t) * 2 ^ t = 2 ^ e := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; ring
  have h1' : ((x >>> t : Int) : ℝ) * 2 ^ t ≤ x := by exact_mod_cast h1
  have h2' : (x : ℝ) < ((x >>> t : Int) : ℝ) * 2 ^ t + 2 ^ t := by exact_mod_cast h2
  have hq : (0 : ℝ) < 2 ^ (e - t) := zpow_pos (by norm_num) _
  have k1 := mul_le_mul_of_nonneg_right h1' hq.le
  have k2 := mul_lt_mul_of_pos_right h2' hq
  have i1 : ((x >>> t : Int) : ℝ) * 2 ^ t * 2 ^ (e - t) = ((x >>> t : Int) : ℝ) * 2 ^ e := by
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ t), he]
  have i2 : (2 : ℝ) ^ t * 2 ^ (e - t) = 2 ^ e := by rw [mul_comm, he]
  rw [i1] at k1
  rw [add_mul, i1, i2] at k2
  rw [abs_le]
  constructor <;> linarith

theorem sum_div_le (s : Finset ℕ) (a : ℕ → ℕ) (P : ℕ) (hP : 0 < P) :
    ∑ k ∈ s, a k / P ≤ (∑ k ∈ s, a k) / P := by
  rw [Nat.le_div_iff_mul_le hP, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => Nat.div_mul_le_self _ _

namespace Ball

theorem l1_eq (cs : Array Int) : l1 cs = ∑ k ∈ range cs.size, (cs.getD k 0).natAbs := by
  have key : ∀ (l : List Int) (acc : ℕ), l.foldl (fun acc c => acc + c.natAbs) acc =
      acc + ∑ k ∈ range l.length, (l.getD k 0).natAbs := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring
  rw [l1, ← Array.foldl_toList, key, Nat.zero_add, Array.length_toList]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem midZ_of_bound (b : Ball) (k : ℕ) (cs : Array Int)
    (hmid : b.mid = cs.map fun c => Word.enc c.toInt64)
    (hc : ∀ k, (cs.getD k 0).natAbs < 2 ^ 63) : b.midZ k = cs.getD k 0 := by
  have h := Word.getD_map cs (fun c => Word.enc c.toInt64) k 0 Word.zero Word.enc_toInt64_zero
  rw [← hmid] at h
  rw [midZ, get, h, Word.dec_enc]
  have := hc k
  exact Word.toInt_toInt64 _ (by omega) (by omega)

theorem shiftInt_of_nonpos (x t : Int) (ht : t ≤ 0) : shiftInt x t = x * 2 ^ (-t).toNat := by
  unfold shiftInt
  split_ifs with h
  · rw [show t = 0 by omega]; simp
  · rw [Int.shiftLeft_eq]

/-- The coefficients of an exact polynomial as reals (value per monomial). -/
noncomputable def realCoef (p : Poly) (k : ℕ) : ℝ := (p.get k : ℝ) * 2 ^ p.exp

theorem eval_realCoef (p : Poly) (z : ℕ → ℝ) :
    p.eval z = evalL p.degs.toList (realCoef p) 0 z := by
  rw [Poly.eval_eq, evalA, ← evalL_smul]
  refine evalL_congr _ 0 (fun k _ => ?_) z
  simp only [realCoef, Poly.get]; ring

/-- A ball made by `ofPolyAt` holds the polynomial.

Proof steps:
* Exact: a left shift
* Rounded: a floor shift, one unit per coefficient -/
theorem ofPolyAt_holds (p : Poly) (e : Int) (b : Ball) (h : ofPolyAt p e = some b) :
    b.Holds p.eval ∧ b.degs = p.degs := by
  unfold ofPolyAt at h
  dsimp only at h
  set cs := Array.ofFn (n := size p.degs) fun k => shiftInt (p.get k) (e - p.exp) with hcs
  by_cases hn : l1 cs < 2 ^ normBits
  swap
  · rw [if_neg hn] at h; exact absurd h (by simp)
  rw [if_pos hn] at h
  obtain rfl := Option.some.inj h
  have hsz : cs.size = size p.degs := by simp [cs]
  have hl1 := l1_eq cs
  have hcs_le : ∀ k, (cs.getD k 0).natAbs ≤ l1 cs := by
    intro k
    by_cases hk : k < cs.size
    · rw [hl1]
      exact Finset.single_le_sum (f := fun k => (cs.getD k 0).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    · simp [Array.getD_eq_getD_getElem?, hk]
  have hc : ∀ k, (cs.getD k 0).natAbs < 2 ^ 63 := fun k =>
    lt_of_le_of_lt (hcs_le k) (lt_trans hn (by norm_num [normBits]))
  have hmid : ∀ k, (Ball.mk p.degs e (cs.map fun c => Word.enc c.toInt64) (l1 cs)
      (if e ≤ p.exp then 0 else size p.degs)).midZ k = cs.getD k 0 :=
    fun k => midZ_of_bound _ k cs rfl hc
  have hget : ∀ k < size p.degs, cs.getD k 0 = shiftInt (p.get k) (e - p.exp) := by
    intro k hk
    simp [cs, Array.getD_eq_getD_getElem?, hk]
  refine ⟨⟨realCoef p, ⟨?_, ?_⟩, eval_realCoef p⟩, rfl⟩
  · simp only [hmid]
    rw [hl1, hsz]
  · simp only [hmid]
    split_ifs with he
    · refine le_of_eq (Eq.trans (Finset.sum_eq_zero fun k hk => ?_) (by simp))
      rw [hget k (Finset.mem_range.mp hk), shiftInt_of_nonpos _ _ (by omega), realCoef]
      push_cast
      rw [abs_eq_zero, sub_eq_zero, mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 2; omega
    · calc ∑ k ∈ range (size p.degs), |((cs.getD k 0 : Int) : ℝ) * 2 ^ e - realCoef p k|
          ≤ ∑ k ∈ range (size p.degs), (2 : ℝ) ^ e := Finset.sum_le_sum fun k hk => by
            rw [hget k (Finset.mem_range.mp hk), shiftInt, if_pos (by omega), realCoef]
            have := abs_shiftRight_sub_le (p.get k) (e - p.exp).toNat e
            rwa [show e - ((e - p.exp).toNat : Int) = p.exp by omega] at this
        _ = (size p.degs : ℕ) * 2 ^ e := by simp

/-- `ofPoly` holds the polynomial. -/
theorem ofPoly_holds (p : Poly) (b : Ball) (h : ofPoly p = some b) :
    b.Holds p.eval ∧ b.degs = p.degs :=
  ofPolyAt_holds p _ b h

theorem natAbs_shiftRight_le (x : Int) (t : ℕ) : (x >>> t).natAbs ≤ x.natAbs / 2 ^ t + 1 := by
  obtain ⟨h1, h2⟩ := shiftRight_bounds x t
  have hP : (0 : Int) < 2 ^ t := by positivity
  have h4 : (x.natAbs : Int) < ((x.natAbs / 2 ^ t : ℕ) + 1 : Int) * 2 ^ t := by
    have h5 := Nat.lt_div_mul_add (a := x.natAbs) (Nat.two_pow_pos t)
    have h6 : x.natAbs < (x.natAbs / 2 ^ t + 1) * 2 ^ t := by
      rw [Nat.add_mul, Nat.one_mul]; exact h5
    exact_mod_cast h6
  have hx1 : x ≤ (x.natAbs : Int) := Int.le_natAbs
  have hx2 : -(x.natAbs : Int) ≤ x := by
    have := Int.natAbs_neg x ▸ Int.le_natAbs (a := -x)
    linarith
  have b1 : x >>> t < ((x.natAbs / 2 ^ t : ℕ) : Int) + 1 :=
    lt_of_mul_lt_mul_right (by linarith) hP.le
  have b2 : -(((x.natAbs / 2 ^ t : ℕ) : Int) + 1) < x >>> t + 1 :=
    lt_of_mul_lt_mul_right (by linarith) hP.le
  generalize x >>> t = q at b1 b2
  generalize x.natAbs / 2 ^ t = N at b1 b2
  omega

theorem le_ceil_mul (a P : ℕ) (hP : 0 < P) : a ≤ (a + P - 1) / P * P := by
  have h := Nat.lt_div_mul_add (a := a + P - 1) hP
  generalize (a + P - 1) / P * P = Q at h
  omega

theorem coarsen_midZ (b : Ball) (t : ℕ) (h0 : t ≠ 0) (h63 : t < 63) (k : ℕ) :
    (coarsen b t).midZ k = b.midZ k >>> t := by
  have hz : (fun w => Word.enc (Word.dec w >>> t.toInt64)) Word.zero = Word.zero := by
    show Word.enc (Word.dec Word.zero >>> t.toInt64) = Word.zero
    rw [Word.dec_zero, Int64.zero_shiftRight]; decide
  have h := Word.getD_map b.mid (fun w => Word.enc (Word.dec w >>> t.toInt64)) k Word.zero
    Word.zero hz
  rw [coarsen, if_neg h0, if_pos h63, midZ, get]
  show (Word.dec ((b.mid.map fun w => Word.enc (Word.dec w >>> t.toInt64)).getD k
    Word.zero)).toInt = _
  rw [h, Word.dec_enc]
  exact Word.toInt_shiftRight _ t (Nat.lt_trans h63 (by norm_num))

/-- Coarsening keeps what the ball holds.

Proof steps:
* The norm: `|x >>> t| ≤ |x| / 2 ^ t + 1`
* The error: the old one, then one unit per coefficient
* Everything into the error -/
theorem coarsen_holds (b : Ball) (t : ℕ) (f : (ℕ → ℝ) → ℝ) (h : b.Holds f) :
    (coarsen b t).Holds f := by
  obtain ⟨c, ⟨hn, he⟩, hf⟩ := h
  by_cases h0 : t = 0
  · subst h0
    rw [show coarsen b 0 = b by simp [coarsen]]
    exact ⟨c, ⟨hn, he⟩, hf⟩
  have hdeg : (coarsen b t).degs = b.degs := by unfold coarsen; split_ifs <;> rfl
  have hexp : (coarsen b t).exp = b.exp + t := by unfold coarsen; split_ifs <;> rfl
  have hp : (0 : ℝ) < 2 ^ b.exp := zpow_pos (by norm_num) _
  have hpt : (2 : ℝ) ^ (b.exp + t) = 2 ^ b.exp * 2 ^ t := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
  refine ⟨c, ⟨?_, ?_⟩, by rw [hdeg]; exact hf⟩
  · by_cases h63 : t < 63
    · have hnorm : (coarsen b t).norm = b.norm / 2 ^ t + size b.degs := by
        simp only [coarsen, if_neg h0, if_pos h63]
      rw [hdeg, hnorm]
      calc ∑ k ∈ range (size b.degs), ((coarsen b t).midZ k).natAbs
          ≤ ∑ k ∈ range (size b.degs), ((b.midZ k).natAbs / 2 ^ t + 1) :=
            Finset.sum_le_sum fun k _ => by
              rw [coarsen_midZ b t h0 h63]; exact natAbs_shiftRight_le _ _
        _ ≤ (∑ k ∈ range (size b.degs), (b.midZ k).natAbs) / 2 ^ t + size b.degs := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one]
            exact Nat.add_le_add_right (sum_div_le _ _ _ (Nat.two_pow_pos t)) _
        _ ≤ b.norm / 2 ^ t + size b.degs := Nat.add_le_add_right (Nat.div_le_div_right hn) _
    · have hz : ∀ k, (coarsen b t).midZ k = 0 := fun k => by
        rw [coarsen, if_neg h0, if_neg h63]
        show (Word.dec ((#[] : Array ℕ).getD k Word.zero)).toInt = 0
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_empty, Option.getD_none, Word.dec_zero]
        rfl
      simp [hz]
  · by_cases h63 : t < 63
    · have herr : (coarsen b t).err = (b.err + 2 ^ t - 1) / 2 ^ t + size b.degs := by
        simp only [coarsen, if_neg h0, if_pos h63]
      rw [hdeg, hexp, herr]
      have hceil : (b.err : ℝ) ≤ (((b.err + 2 ^ t - 1) / 2 ^ t : ℕ) : ℝ) * 2 ^ t := by
        exact_mod_cast le_ceil_mul b.err (2 ^ t) (Nat.two_pow_pos t)
      calc ∑ k ∈ range (size b.degs), |((coarsen b t).midZ k : ℝ) * 2 ^ (b.exp + t) - c k|
          ≤ ∑ k ∈ range (size b.degs), (2 ^ (b.exp + t) +
              |(b.midZ k : ℝ) * 2 ^ b.exp - c k|) := Finset.sum_le_sum fun k _ => by
            rw [coarsen_midZ b t h0 h63]
            have := abs_shiftRight_sub_le (b.midZ k) t (b.exp + t)
            rw [show b.exp + (t : Int) - t = b.exp by ring] at this
            calc |((b.midZ k >>> t : Int) : ℝ) * 2 ^ (b.exp + t) - c k|
                = |(((b.midZ k >>> t : Int) : ℝ) * 2 ^ (b.exp + t) - (b.midZ k : ℝ) * 2 ^ b.exp)
                    + ((b.midZ k : ℝ) * 2 ^ b.exp - c k)| := by ring_nf
              _ ≤ _ := (abs_add_le _ _).trans (by linarith)
        _ = size b.degs * 2 ^ (b.exp + t) +
              ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ) * 2 ^ b.exp - c k| := by
            rw [Finset.sum_add_distrib]; simp
        _ ≤ size b.degs * 2 ^ (b.exp + t) + b.err * 2 ^ b.exp := by linarith
        _ ≤ (((b.err + 2 ^ t - 1) / 2 ^ t + size b.degs : ℕ) : ℝ) * 2 ^ (b.exp + t) := by
            rw [hpt]; push_cast; nlinarith
    · have hz : ∀ k, (coarsen b t).midZ k = 0 := fun k => by
        rw [coarsen, if_neg h0, if_neg h63]
        show (Word.dec ((#[] : Array ℕ).getD k Word.zero)).toInt = 0
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_empty, Option.getD_none, Word.dec_zero]
        rfl
      have herr : (coarsen b t).err = (b.err + b.norm + 2 ^ t - 1) / 2 ^ t := by
        simp only [coarsen, if_neg h0, if_neg h63]
      rw [hdeg, hexp, herr]
      simp only [hz, Int.cast_zero, zero_mul, zero_sub, abs_neg]
      have hnorm : ∑ k ∈ range (size b.degs), |c k| ≤ (b.norm + b.err : ℝ) * 2 ^ b.exp := by
        calc ∑ k ∈ range (size b.degs), |c k|
            ≤ ∑ k ∈ range (size b.degs), (|(b.midZ k : ℝ)| * 2 ^ b.exp +
                |(b.midZ k : ℝ) * 2 ^ b.exp - c k|) := Finset.sum_le_sum fun k _ => by
              have h1 := abs_sub_abs_le_abs_sub (c k) ((b.midZ k : ℝ) * 2 ^ b.exp)
              rw [abs_sub_comm (c k), abs_mul, abs_of_pos hp] at h1
              linarith
          _ = (∑ k ∈ range (size b.degs), |(b.midZ k : ℝ)|) * 2 ^ b.exp +
                ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ) * 2 ^ b.exp - c k| := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ ≤ b.norm * 2 ^ b.exp + b.err * 2 ^ b.exp := by
              gcongr
              have : ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ)| =
                  ((∑ k ∈ range (size b.degs), (b.midZ k).natAbs : ℕ) : ℝ) := by
                push_cast; exact Finset.sum_congr rfl fun k _ => by
                  rw [Nat.cast_natAbs, Int.cast_abs]
              rw [this]; exact_mod_cast hn
          _ = _ := by ring
      have hceil : ((b.err + b.norm : ℕ) : ℝ) ≤
          (((b.err + b.norm + 2 ^ t - 1) / 2 ^ t : ℕ) : ℝ) * 2 ^ t := by
        exact_mod_cast le_ceil_mul (b.err + b.norm) (2 ^ t) (Nat.two_pow_pos t)
      rw [hpt]
      push_cast at hceil
      nlinarith

/-- Reduction keeps what the ball holds. -/
theorem reduce_holds (b : Ball) (bits : ℕ) (b' : Ball) (h : reduce b bits = some b')
    (f : (ℕ → ℝ) → ℝ) (hb : b.Holds f) : b'.Holds f ∧ b'.norm < 2 ^ bits ∧ b'.degs = b.degs := by
  unfold reduce at h
  by_cases h1 : b.norm < 2 ^ bits
  · rw [if_pos h1] at h
    obtain rfl := Option.some.inj h; exact ⟨hb, h1, rfl⟩
  rw [if_neg h1] at h
  dsimp only at h
  by_cases h2 : (coarsen b (Nat.log2 b.norm + 2 - bits)).norm < 2 ^ bits
  · rw [if_pos h2] at h
    obtain rfl := Option.some.inj h
    refine ⟨coarsen_holds b _ f hb, h2, ?_⟩
    unfold coarsen; split_ifs <;> rfl
  · rw [if_neg h2] at h; exact absurd h (by simp)

end Ball

end Nieuwland.HigherDimensions.Arith
