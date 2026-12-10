import HigherDimensions.Modules.Arith.BallBounds

/-!
# Fixed-point balls: accumulation modulo 2^64

Soundness of `Code/Ball.lean`, part 3: the accumulating loops add exact word products modulo
`2 ^ 64` (`Rep`), and a scatter of values whose l1 norm is below `2 ^ 63` is exact
(`scatter_holds`). The operations below reduce to it.
-/

/-! ## Accumulating words: scatters modulo `2 ^ 64` -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

namespace Word

theorem bmod64 (x : Int) (h : |x| < 2 ^ 63) : x.bmod (2 ^ 64) = x := by
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- A product of words that fits is exact. -/
theorem toInt_mul_of (a b : Int64) (h : |a.toInt * b.toInt| < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul, bmod64 _ h]

end Word

namespace Ball

/-- `acc` holds the integers `M k` modulo `2 ^ 64` (at its indices). -/
def Rep (acc : Array ℕ) (M : ℕ → ℤ) : Prop :=
  ∀ k < acc.size, (Word.dec (acc.getD k Word.zero)).toBitVec = BitVec.ofInt 64 (M k)

theorem Rep.congr {acc : Array ℕ} {M M' : ℕ → ℤ} (h : Rep acc M) (hM : ∀ k, M k = M' k) :
    Rep acc M' :=
  fun k hk => (h k hk).trans (by rw [hM k])

theorem rep_replicate (n : ℕ) : Rep (Array.replicate n Word.zero) fun _ => 0 := by
  intro k _
  have h0 : (Array.replicate n Word.zero).getD k Word.zero = Word.zero := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl
  rw [h0, Word.dec_zero]
  show (0 : Int64).toBitVec = BitVec.ofInt 64 0
  decide

/-- Adding a word to one entry adds its value to the model. -/
theorem rep_modify {acc : Array ℕ} {M : ℕ → ℤ} (h : Rep acc M) (idx : ℕ) (y : Int64) :
    Rep (acc.modify idx fun v => Word.enc (Word.dec v + y))
      (fun k => M k + if k = idx then y.toInt else 0) := by
  intro k hk
  rw [Array.size_modify] at hk
  show (Word.dec ((acc.modify idx fun v => Word.enc (Word.dec v + y)).getD k Word.zero)).toBitVec =
    BitVec.ofInt 64 (M k + if k = idx then y.toInt else 0)
  by_cases hki : idx = k
  · subst hki
    rw [Word.getD_modify_self acc idx (fun v => Word.enc (Word.dec v + y)) Word.zero hk]
    show (Word.dec (Word.enc (Word.dec (acc.getD idx Word.zero) + y))).toBitVec = _
    rw [Word.dec_enc, Int64.toBitVec_add, h idx hk, if_pos rfl, BitVec.ofInt_add,
      ← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  · rw [Word.getD_modify_ne acc idx k _ Word.zero hki, h k hk, if_neg (Ne.symm hki), add_zero]

theorem size_modify_enc (acc : Array ℕ) (idx : ℕ) (f : ℕ → ℕ) :
    (acc.modify idx f).size = acc.size := Array.size_modify ..

/-- The value of an entry whose model is small enough. -/
theorem Rep.toInt {acc : Array ℕ} {M : ℕ → ℤ} (h : Rep acc M) {k : ℕ} (hk : k < acc.size)
    (hb : |M k| < 2 ^ 63) : (Word.dec (acc.getD k Word.zero)).toInt = M k := by
  rw [← Int64.toInt_toBitVec, h k hk, BitVec.toInt_ofInt]
  exact Word.bmod64 _ hb

/-! ### A ball from a scatter -/

/-- A ball whose midpoint is a scatter of integer values `v x` (at `idx x`) holds the scatter of
real values `g x` within the l1 distance of `v * 2 ^ e` and `g`; its l1 norm is at most that of
the values.

Proof steps:
* Every value lands in exactly one index
* The norm is the true l1 norm
* The error
* The value -/
theorem scatter_holds {ι : Type*} (s : Finset ι) (degs : Array ℕ) (e : ℤ) (acc : Array ℕ)
    (err : ℕ) (idx : ι → ℕ) (v : ι → ℤ) (g : ι → ℝ) (hsize : acc.size = size degs)
    (hidx : ∀ x ∈ s, idx x < size degs)
    (hrep : Rep acc fun T => ∑ x ∈ s, if T = idx x then v x else 0)
    (hv : ∑ x ∈ s, |v x| < 2 ^ 63)
    (herr : ∑ x ∈ s, |(v x : ℝ) * 2 ^ e - g x| ≤ err * 2 ^ e) :
    (Ball.mk degs e acc (l1w acc) err).Holds
      (fun z => ∑ x ∈ s, g x * monoL degs.toList (idx x) z) ∧
    ((l1w acc : ℕ) : ℤ) ≤ ∑ x ∈ s, |v x| := by
  set b : Ball := Ball.mk degs e acc (l1w acc) err
  have hsum : ∀ T, |∑ x ∈ s, if T = idx x then v x else 0| ≤
      ∑ x ∈ s, if T = idx x then |v x| else 0 := fun T =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => by split_ifs <;> simp)
  have hone : ∀ {α : Type} [AddCommMonoid α] (F : ι → α), ∀ x ∈ s,
      ∑ T ∈ range (size degs), (if T = idx x then F x else 0) = F x := by
    intro α _ F x hx
    rw [Finset.sum_ite_eq']
    simp [hidx x hx]
  have hM : ∀ T < size degs, b.midZ T = ∑ x ∈ s, if T = idx x then v x else 0 := by
    intro T hT
    refine hrep.toInt (by rw [hsize]; exact hT) ?_
    refine lt_of_le_of_lt ((hsum T).trans ?_) hv
    exact Finset.sum_le_sum fun x _ => by split_ifs <;> simp
  have hl1 : ((l1w acc : ℕ) : ℤ) ≤ ∑ x ∈ s, |v x| := by
    rw [l1w_eq b hsize]
    push_cast
    calc ∑ T ∈ range (size degs), |b.midZ T|
        ≤ ∑ T ∈ range (size degs), ∑ x ∈ s, if T = idx x then |v x| else 0 :=
          Finset.sum_le_sum fun T hT => by
            rw [hM T (Finset.mem_range.mp hT)]; exact hsum T
      _ = ∑ x ∈ s, |v x| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x hx => hone (fun x => |v x|) x hx
  refine ⟨⟨fun T => ∑ x ∈ s, if T = idx x then g x else 0, ⟨?_, ?_⟩, fun z => ?_⟩, hl1⟩
  · show _ ≤ l1w acc
    rw [l1w_eq b hsize]
  · calc ∑ T ∈ range (size degs), |(b.midZ T : ℝ) * 2 ^ e - ∑ x ∈ s, if T = idx x then g x else 0|
        = ∑ T ∈ range (size degs), |∑ x ∈ s, if T = idx x then (v x : ℝ) * 2 ^ e - g x else 0| :=
          Finset.sum_congr rfl fun T hT => by
            rw [hM T (Finset.mem_range.mp hT)]
            push_cast
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      _ ≤ ∑ T ∈ range (size degs), ∑ x ∈ s, if T = idx x then |(v x : ℝ) * 2 ^ e - g x| else 0 :=
          Finset.sum_le_sum fun T _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ => by split_ifs <;> simp)
      _ = ∑ x ∈ s, |(v x : ℝ) * 2 ^ e - g x| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x hx => hone (fun x => |(v x : ℝ) * 2 ^ e - g x|) x hx
      _ ≤ err * 2 ^ e := herr
  · show _ = evalL degs.toList (fun T => ∑ x ∈ s, if T = idx x then g x else 0) 0 z
    rw [evalL_flat]
    simp only [Nat.zero_add, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← hone (fun x => g x * monoL degs.toList (idx x) z) x hx]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rw [h]
    · simp

/-! ### The loops -/

/-- `addLoop` adds `v k` at `rp[k]` for the next `n` indices (`v k = 0` where the coefficient
is zero, and the value of the word otherwise). -/
theorem rep_addLoop (b : Ball) (rp : Array ℕ) (m st : Int64) (v : ℕ → ℤ)
    (h0 : ∀ k, b.get k = 0 → v k = 0) (h1 : ∀ k, b.get k ≠ 0 → ((m * b.get k) >>> st).toInt = v k) :
    ∀ (n k : ℕ) (acc : Array ℕ) (M : ℕ → ℤ), Rep acc M →
      (addLoop b rp m st n k acc).size = acc.size ∧ Rep (addLoop b rp m st n k acc)
        (fun T => M T + ∑ u ∈ range n, if T = rp.getD (k + u) 0 then v (k + u) else 0)
  | 0, k, acc, M, h => ⟨rfl, h.congr fun T => by simp⟩
  | n + 1, k, acc, M, h => by
    have e : ∀ u, k + 1 + u = k + (u + 1) := fun u => by omega
    rw [addLoop]
    split_ifs with hx
    · obtain ⟨hs, hr⟩ := rep_addLoop b rp m st v h0 h1 n (k + 1) acc M h
      refine ⟨hs, hr.congr fun T => ?_⟩
      try dsimp only
      rw [Finset.sum_range_succ']
      simp only [e, Nat.add_zero, h0 k hx, ite_self, add_zero]
    · obtain ⟨hs, hr⟩ := rep_addLoop b rp m st v h0 h1 n (k + 1) _ _ (rep_modify h (rp.getD k 0)
        ((m * b.get k) >>> st))
      refine ⟨hs.trans (Array.size_modify ..), hr.congr fun T => ?_⟩
      try dsimp only
      rw [Finset.sum_range_succ', h1 k hx]
      simp only [e, Nat.add_zero]
      ring

/-- `addLoopId` adds `v k` at `k`. -/
theorem rep_addLoopId (b : Ball) (m st : Int64) (v : ℕ → ℤ)
    (h0 : ∀ k, b.get k = 0 → v k = 0) (h1 : ∀ k, b.get k ≠ 0 → ((m * b.get k) >>> st).toInt = v k) :
    ∀ (n k : ℕ) (acc : Array ℕ) (M : ℕ → ℤ), Rep acc M →
      (addLoopId b m st n k acc).size = acc.size ∧ Rep (addLoopId b m st n k acc)
        (fun T => M T + ∑ u ∈ range n, if T = k + u then v (k + u) else 0)
  | 0, k, acc, M, h => ⟨rfl, h.congr fun T => by simp⟩
  | n + 1, k, acc, M, h => by
    have e : ∀ u, k + 1 + u = k + (u + 1) := fun u => by omega
    rw [addLoopId]
    split_ifs with hx
    · obtain ⟨hs, hr⟩ := rep_addLoopId b m st v h0 h1 n (k + 1) acc M h
      refine ⟨hs, hr.congr fun T => ?_⟩
      try dsimp only
      rw [Finset.sum_range_succ']
      simp only [e, Nat.add_zero, h0 k hx, ite_self, add_zero]
    · obtain ⟨hs, hr⟩ := rep_addLoopId b m st v h0 h1 n (k + 1) _ _ (rep_modify h k
        ((m * b.get k) >>> st))
      refine ⟨hs.trans (Array.size_modify ..), hr.congr fun T => ?_⟩
      try dsimp only
      rw [Finset.sum_range_succ', h1 k hx]
      simp only [e, Nat.add_zero]
      ring

/-- `rowAdd` adds `v u` at `(base + u) * S + r` for the next `n` rows `u`. -/
theorem rep_rowAdd (W : Array ℕ) (x : Int64) (j d1 S r base : ℕ) (v : ℕ → ℤ)
    (h1 : ∀ u, (Word.dec (W.getD (u * d1 + j) Word.zero) * x).toInt = v u) :
    ∀ (n k : ℕ) (acc : Array ℕ) (M : ℕ → ℤ), Rep acc M →
      (rowAdd W x j d1 S r base n k acc).size = acc.size ∧ Rep (rowAdd W x j d1 S r base n k acc)
        (fun T => M T + ∑ u ∈ range n, if T = (base + (k + u)) * S + r then v (k + u) else 0)
  | 0, k, acc, M, h => ⟨rfl, h.congr fun T => by simp⟩
  | n + 1, k, acc, M, h => by
    have e : ∀ u, k + 1 + u = k + (u + 1) := fun u => by omega
    rw [rowAdd]
    obtain ⟨hs, hr⟩ := rep_rowAdd W x j d1 S r base v h1 n (k + 1) _ _ (rep_modify h
      ((base + k) * S + r) (Word.dec (W.getD (k * d1 + j) Word.zero) * x))
    refine ⟨hs.trans (Array.size_modify ..), hr.congr fun T => ?_⟩
    try dsimp only
    rw [Finset.sum_range_succ', h1 k]
    simp only [e, Nat.add_zero]
    ring

/-- `fibreLoop` adds `V m u` at `(m / S / d1 * d1' + u) * S + m % S` for the next `n` input
indices `m` and the rows `u < d1'`. -/
theorem rep_fibreLoop (b : Ball) (W : Array ℕ) (d1 d1' S : ℕ) (V : ℕ → ℕ → ℤ)
    (h0 : ∀ m u, b.get m = 0 → V m u = 0)
    (h1 : ∀ m u, b.get m ≠ 0 →
      (Word.dec (W.getD (u * d1 + m / S % d1) Word.zero) * b.get m).toInt = V m u) :
    ∀ (n m : ℕ) (acc : Array ℕ) (M : ℕ → ℤ), Rep acc M →
      (fibreLoop b W d1 d1' S n m acc).size = acc.size ∧ Rep (fibreLoop b W d1 d1' S n m acc)
        (fun T => M T + ∑ w ∈ range n, ∑ u ∈ range d1',
          if T = ((m + w) / S / d1 * d1' + u) * S + (m + w) % S then V (m + w) u else 0)
  | 0, m, acc, M, h => ⟨rfl, h.congr fun T => by simp⟩
  | n + 1, m, acc, M, h => by
    have e : ∀ w, m + 1 + w = m + (w + 1) := fun w => by omega
    rw [fibreLoop]
    split_ifs with hx
    · obtain ⟨hs, hr⟩ := rep_fibreLoop b W d1 d1' S V h0 h1 n (m + 1) acc M h
      refine ⟨hs, hr.congr fun T => ?_⟩
      try dsimp only
      have hz : ∀ u, V m u = 0 := fun u => h0 m u hx
      rw [Finset.sum_range_succ']
      simp only [e, Nat.add_zero, hz, ite_self, Finset.sum_const_zero, add_zero]
    · obtain ⟨hs0, hr0⟩ := rep_rowAdd W (b.get m) (m / S % d1) d1 S (m % S) (m / S / d1 * d1')
        (V m) (fun u => h1 m u hx) d1' 0 acc M h
      obtain ⟨hs, hr⟩ := rep_fibreLoop b W d1 d1' S V h0 h1 n (m + 1) _ _ hr0
      refine ⟨hs.trans hs0, hr.congr fun T => ?_⟩
      try dsimp only
      rw [Finset.sum_range_succ']
      simp only [e, Nat.add_zero, Nat.zero_add]
      ring

/-- `mulRow` adds `V k` at `base + rq[k]` for the listed indices `k = nz[t]`. -/
theorem rep_mulRow (q : Ball) (rq nz : Array ℕ) (x : Int64) (base : ℕ) (V : ℕ → ℤ)
    (h1 : ∀ k, (x * q.get k).toInt = V k) :
    ∀ (n t : ℕ) (acc : Array ℕ) (M : ℕ → ℤ), Rep acc M →
      (mulRow q rq nz x base n t acc).size = acc.size ∧ Rep (mulRow q rq nz x base n t acc)
        (fun T => M T + ∑ u ∈ range n,
          if T = base + rq.getD (nz.getD (t + u) 0) 0 then V (nz.getD (t + u) 0) else 0)
  | 0, t, acc, M, h => ⟨rfl, h.congr fun T => by simp⟩
  | n + 1, t, acc, M, h => by
    have e : ∀ u, t + 1 + u = t + (u + 1) := fun u => by omega
    rw [mulRow]
    try dsimp only
    obtain ⟨hs, hr⟩ := rep_mulRow q rq nz x base V h1 n (t + 1) _ _ (rep_modify h
      (base + rq.getD (nz.getD t 0) 0) (x * q.get (nz.getD t 0)))
    refine ⟨hs.trans (Array.size_modify ..), hr.congr fun T => ?_⟩
    try dsimp only
    rw [Finset.sum_range_succ', h1]
    simp only [e, Nat.add_zero]
    ring

/-- `mulLoop` adds `V k₁ k₂` at `rp[k₁] + rq[k₂]` for the next `n` indices `k₁` and the listed
`k₂ = nz[w]`. -/
theorem rep_mulLoop (p q : Ball) (rp rq nz : Array ℕ) (V : ℕ → ℕ → ℤ)
    (h0 : ∀ k₁ k₂, p.get k₁ = 0 → V k₁ k₂ = 0)
    (h1 : ∀ k₁ k₂, p.get k₁ ≠ 0 → (p.get k₁ * q.get k₂).toInt = V k₁ k₂) :
    ∀ (n k : ℕ) (acc : Array ℕ) (M : ℕ → ℤ), Rep acc M →
      (mulLoop p q rp rq nz n k acc).size = acc.size ∧ Rep (mulLoop p q rp rq nz n k acc)
        (fun T => M T + ∑ u ∈ range n, ∑ w ∈ range nz.size,
          if T = rp.getD (k + u) 0 + rq.getD (nz.getD w 0) 0 then V (k + u) (nz.getD w 0)
          else 0)
  | 0, k, acc, M, h => ⟨rfl, h.congr fun T => by simp⟩
  | n + 1, k, acc, M, h => by
    have e : ∀ u, k + 1 + u = k + (u + 1) := fun u => by omega
    rw [mulLoop]
    split_ifs with hx
    · obtain ⟨hs, hr⟩ := rep_mulLoop p q rp rq nz V h0 h1 n (k + 1) acc M h
      refine ⟨hs, hr.congr fun T => ?_⟩
      try dsimp only
      have hz : ∀ k₂, V k k₂ = 0 := fun k₂ => h0 k k₂ hx
      rw [Finset.sum_range_succ']
      simp only [e, Nat.add_zero, hz, ite_self, Finset.sum_const_zero, add_zero]
    · obtain ⟨hs0, hr0⟩ := rep_mulRow q rq nz (p.get k) (rp.getD k 0) (V k)
        (fun k₂ => h1 k k₂ hx) nz.size 0 acc M h
      obtain ⟨hs, hr⟩ := rep_mulLoop p q rp rq nz V h0 h1 n (k + 1) _ _ hr0
      refine ⟨hs.trans hs0, hr.congr fun T => ?_⟩
      try dsimp only
      rw [Finset.sum_range_succ']
      simp only [e, Nat.add_zero, Nat.zero_add]
      ring

/-- A sum over the listed nonzero indices is the sum over all indices, for terms that vanish at
the zero coefficients. -/
theorem sum_nonzeros (b : Ball) {α : Type*} [AddCommMonoid α] (F : ℕ → α)
    (hF : ∀ k, b.get k = 0 → F k = 0) : ∀ (n k : ℕ) (acc : Array ℕ),
      ∑ w ∈ range (nonzeros b n k acc).size, F ((nonzeros b n k acc).getD w 0) =
        ∑ w ∈ range acc.size, F (acc.getD w 0) + ∑ u ∈ range n, F (k + u)
  | 0, k, acc => by simp [nonzeros]
  | n + 1, k, acc => by
    rw [nonzeros, sum_nonzeros b F hF n (k + 1), Finset.sum_range_succ' (fun u => F (k + u))]
    simp only [Nat.add_zero]
    have hshift : ∑ u ∈ range n, F (k + 1 + u) = ∑ u ∈ range n, F (k + (u + 1)) :=
      Finset.sum_congr rfl fun u _ => by rw [show k + 1 + u = k + (u + 1) by omega]
    split_ifs with hx
    · rw [hshift, hF k hx, add_zero]
    · have hp : ∀ w ∈ range acc.size, F ((acc.push k).getD w 0) = F (acc.getD w 0) :=
        fun w hw => by
          congr 1
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
          rw [if_neg (by simp at hw; omega)]
      have hl : (acc.push k).getD acc.size 0 = k := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      rw [Array.size_push, Finset.sum_range_succ, Finset.sum_congr rfl hp, hl, hshift]
      abel

end Ball

end Nieuwland.HigherDimensions.Arith
