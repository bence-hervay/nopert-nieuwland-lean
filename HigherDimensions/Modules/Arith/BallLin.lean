import HigherDimensions.Modules.Arith.BallMaps

/-!
# Fixed-point balls: linear combinations

Soundness of `Code/Ball.lean`, part 5: `lin` (`lin_holds`, `lin_holds'`), `add`, `sub` and
`scale`.
-/

/-! ## Linear combinations -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout Poly

theorem list_mapM_some {α β : Type} (f : α → Option β) (R : α → β → Prop)
    (hR : ∀ x y, f x = some y → R x y) : ∀ (l : List α) (l' : List β), l.mapM f = some l' →
      l'.length = l.length ∧ ∀ i (h1 : i < l.length) (h2 : i < l'.length), R l[i] l'[i]
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun i h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    rcases hfa : f a with _ | b
    · simp [hfa] at h
    rcases hl : l.mapM f with _ | bs
    · simp [hfa, hl] at h
    simp only [hfa, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := list_mapM_some f R hR l bs hl
    refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
    rcases i with _ | i
    · exact hR a b hfa
    · exact hall i (by simpa using h1) (by simpa using h2)

theorem array_mapM_some {α β : Type} (f : α → Option β) (R : α → β → Prop)
    (hR : ∀ x y, f x = some y → R x y) (as : Array α) (bs : Array β) (h : as.mapM f = some bs) :
    bs.size = as.size ∧ ∀ i (h1 : i < as.size) (h2 : i < bs.size), R as[i] bs[i] := by
  rw [Array.mapM_eq_mapM_toList] at h
  rcases hl : as.toList.mapM f with _ | l'
  · simp [hl] at h
  simp only [hl, Functor.map, Option.map_some, Option.some.injEq] at h
  subst h
  obtain ⟨hlen, hall⟩ := list_mapM_some f R hR as.toList l' hl
  refine ⟨by simpa using hlen, fun i h1 h2 => ?_⟩
  have := hall i (by simpa using h1) (by simpa using h2)
  simpa using this

theorem size_pad_eq (degs : Array ℕ) (n : ℕ) : size (pad degs n) = size degs := by
  simp only [size, pad_toList, sizeL_append, sizeL_replicate_zero, Nat.mul_one]

theorem getD_of_lt {α : Type} [Inhabited α] (a : Array α) (t : ℕ) (h : t < a.size) :
    a.getD t default = a[t] := by
  simp [Array.getD_eq_getD_getElem?, h]

namespace Ball

/-- The layout of `lin` dominates every term's. -/
theorem linDegs_le' (ts : Array (Dy × Bool × Ball)) (t : ℕ) (ht : t < ts.size) :
    ts[t].2.2.degs.size ≤ (linDegsB ts).size ∧ ∀ i, deg ts[t].2.2.degs i ≤ deg (linDegsB ts) i := by
  have key := fold_invariant (fun m (acc : Array ℕ) => ∀ t (ht : t < ts.size), t < m →
      ts[t].2.2.degs.size ≤ acc.size ∧ ∀ i, deg ts[t].2.2.degs i ≤ deg acc i) ts.size
    (fun t h acc => join acc ts[t].2.2.degs) #[] (fun _ _ h => absurd h (Nat.not_lt_zero _))
    fun m hm acc h t ht htm => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp htm with htm | rfl
      · obtain ⟨h1, h2⟩ := h t ht htm
        exact ⟨by rw [size_join]; omega, fun i => (h2 i).trans (deg_join_left _ _ i)⟩
      · exact ⟨by rw [size_join]; omega, fun i => deg_join_right _ _ i⟩
  exact key t ht ht

/-- The index of coefficient `k` of a term with layout `bdegs` in the joined layout `degs`. -/
def linIdx (degs bdegs : Array ℕ) (k : ℕ) : ℕ :=
  if bdegs = degs then k else remapL (pad bdegs degs.size).toList degs.toList k

theorem linIdx_spec (degs bdegs : Array ℕ) (hn : bdegs.size ≤ degs.size)
    (hd : ∀ i, deg bdegs i ≤ deg degs i) :
    (∀ k < size bdegs, linIdx degs bdegs k < size degs) ∧
    ∀ (c : ℕ → ℝ) z, ∑ k ∈ range (size bdegs), c k * monoL degs.toList (linIdx degs bdegs k) z =
      evalL bdegs.toList c 0 z := by
  unfold linIdx
  by_cases hdeg : bdegs = degs
  · subst hdeg
    simp only [if_true]
    exact ⟨fun k hk => hk, fun c z => by rw [evalL_flat]; simp [size]⟩
  · simp only [hdeg, if_false]
    set fl := pad bdegs degs.size
    have hfl : fl.toList.length = degs.size := by simp [fl, size_pad]; omega
    have hsfl : sizeL fl.toList = size bdegs := size_pad_eq bdegs degs.size
    have hdom : Dom3 fl.toList (List.replicate degs.size 0) degs.toList :=
      dom3_of_getElem _ _ _ (by rw [hfl]; rfl) (by simp) fun i hi => by
        have hi' : i < degs.size := by simpa using hi
        rw [getElem_pad_toList, List.getElem_replicate, Nat.add_zero, Array.getElem_toList]
        have := hd i
        simp only [deg, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi',
          Option.getD_some] at this
        rw [Array.getD_eq_getD_getElem?]; exact this
    have hmono : ∀ k < sizeL fl.toList, remapL fl.toList degs.toList k < sizeL degs.toList ∧
        ∀ z, monoL degs.toList (remapL fl.toList degs.toList k) z = monoL fl.toList k z := by
      intro k hk
      have h1 := fun z => remapL_mul degs.toList _ _ hdom k 0 hk (by simp [sizeL_replicate_zero]) z
      refine ⟨?_, fun z => ?_⟩
      · have := (h1 fun _ => 0).1
        rwa [remapL_zero, Nat.add_zero] at this
      · have := (h1 z).2
        rwa [remapL_zero, Nat.add_zero, monoL_zero, mul_one] at this
    refine ⟨fun k hk => (hmono k (by rw [hsfl]; exact hk)).1, fun c z => ?_⟩
    rw [← evalL_append_zeros _ (degs.size - bdegs.size), ← pad_toList, evalL_flat, hsfl]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.zero_add, (hmono k (by rw [hsfl]; exact Finset.mem_range.mp hk)).2 z]

theorem remap_getD (fr tg : Array ℕ) (k : ℕ) (hk : k < sizeL fr.toList) :
    (remap fr tg).getD k 0 = remapL fr.toList tg.toList k := by
  obtain ⟨_, hg⟩ := remapA_spec fr.toList tg.toList
  have := hg k hk
  rw [Array.getElem?_toList] at this
  show (remapA fr.toList tg.toList).getD k 0 = _
  rw [Array.getD_eq_getD_getElem?, this, Option.getD_some]

/-- One term of `lin` adds `(m * mid_k) >>> s` at the term's indices in the joined layout. -/
theorem addInto_spec (out degs : Array ℕ) (m : Int64) (s : ℕ) (b : Ball) (M : ℕ → ℤ)
    (hrep : Rep out M) (hs : s < 64)
    (hm : ∀ k < size b.degs, |m.toInt * b.midZ k| < 2 ^ 63) :
    (addInto out degs m s b).size = out.size ∧
      Rep (addInto out degs m s b) (fun T => M T + ∑ k ∈ range (size b.degs),
        if T = linIdx degs b.degs k then (m.toInt * b.midZ k) >>> s else 0) := by
  set v : ℕ → ℤ := fun k => ((m * b.get k) >>> s.toInt64).toInt
  have h0 : ∀ k, b.get k = 0 → v k = 0 := fun k hk => by simp [v, hk]
  have hval : ∀ k < size b.degs, v k = (m.toInt * b.midZ k) >>> s := by
    intro k hk
    simp only [v]
    rw [Word.toInt_shiftRight _ s hs, Word.toInt_mul_of _ _ (hm k hk)]; rfl
  unfold addInto
  split_ifs with hdeg
  · have hdeg' : b.degs = degs := by simpa using hdeg
    obtain ⟨hs1, hr1⟩ := rep_addLoopId b m s.toInt64 v h0 (fun _ _ => rfl) (size degs) 0 out M
      hrep
    refine ⟨hs1, hr1.congr fun T => ?_⟩
    congr 1
    rw [show size degs = size b.degs by rw [hdeg']]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.zero_add, hval k (Finset.mem_range.mp hk), linIdx, if_pos hdeg']
  · have hdeg' : b.degs ≠ degs := by simpa using hdeg
    set fl := pad b.degs degs.size
    have hsfl : sizeL fl.toList = size b.degs := size_pad_eq b.degs degs.size
    obtain ⟨hs1, hr1⟩ := rep_addLoop b (remap fl degs) m s.toInt64 v h0 (fun _ _ => rfl)
      (size fl) 0 out M hrep
    refine ⟨hs1, hr1.congr fun T => ?_⟩
    congr 1
    rw [show size fl = size b.degs from hsfl]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [Nat.zero_add, hval k hk', remap_getD _ _ _ (by rw [hsfl]; exact hk'), linIdx,
      if_neg hdeg']

/-- The weighted ghost of a term is within `we * 2 ^ (c.exp + b.exp)` of `c * mid`, where `we`
counts the ball's error times the weight and, for a rounded weight, the rounding on the ball. -/
theorem term_err (c : Dy) (ex : Bool) (b : Ball) (w : ℝ) (cg : ℕ → ℝ) (hc : Encl b cg)
    (hw : |c.val - w| ≤ if ex then 0 else 2 ^ c.exp) :
    ∑ k ∈ range (size b.degs), |(c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k| ≤
      ((c.man.natAbs * b.err + (if ex then 0 else b.norm + b.err) : ℕ) : ℝ) *
        2 ^ (c.exp + b.exp) := by
  have hP : (0 : ℝ) < 2 ^ b.exp := zpow_pos (by norm_num) _
  have hC : (0 : ℝ) < 2 ^ c.exp := zpow_pos (by norm_num) _
  have hcv : c.val = c.man * 2 ^ c.exp := rfl
  have hsplit : ∀ k, (c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k =
      c.val * ((b.midZ k : ℝ) * 2 ^ b.exp - cg k) + (c.val - w) * cg k := by
    intro k; rw [hcv, zpow_add₀ two_ne_zero]; ring
  have hw' : |c.val - w| ≤ (if ex then 0 else 1 : ℝ) * 2 ^ c.exp := by
    split_ifs at hw ⊢ <;> simp_all
  have hex : (0 : ℝ) ≤ (if ex then 0 else 1 : ℝ) := by split_ifs <;> norm_num
  calc ∑ k ∈ range (size b.degs), |(c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k|
      ≤ ∑ k ∈ range (size b.degs), (|c.val| * |(b.midZ k : ℝ) * 2 ^ b.exp - cg k| +
          (if ex then 0 else 1 : ℝ) * 2 ^ c.exp * |cg k|) := Finset.sum_le_sum fun k _ => by
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
    _ = |c.val| * ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ) * 2 ^ b.exp - cg k| +
          (if ex then 0 else 1 : ℝ) * 2 ^ c.exp * ∑ k ∈ range (size b.degs), |cg k| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ |c.val| * (b.err * 2 ^ b.exp) +
          (if ex then 0 else 1 : ℝ) * 2 ^ c.exp * ((b.norm + b.err) * 2 ^ b.exp) := by
        gcongr
        · exact hc.2
        · exact sum_abs_ghost_le b hc
    _ = _ := by
        rw [hcv, abs_mul, abs_of_pos hC, zpow_add₀ two_ne_zero]
        split_ifs <;> push_cast [Nat.cast_natAbs, Int.cast_abs] <;> ring

/-- The plan of one term: its multiplier is exact in 64 bits, and its contributions are bounded
by the planned norm and error.

Proof steps:
* `Σ |c.man * x_k| ≤ wn`
* The result's unit is finer: an exact left shift of the weight
* Coarser: a floor shift by `t < 63`
* Far below: the whole term into the error
* `|w| Σ |cg| ≤ (wn + we) 2 ^ (c.exp + b.exp)` -/
theorem termPlan_spec (c : Dy) (ex : Bool) (b : Ball) (e : ℤ) (w : ℝ) (cg : ℕ → ℝ)
    (hc : Encl b cg) (hcn : c.man.natAbs * b.norm < 2 ^ 62)
    (hw : |c.val - w| ≤ if ex then 0 else 2 ^ c.exp)
    (hpn : (termPlan c ex b e).2.2.1 < 2 ^ 62) :
    (termPlan c ex b e).2.1 < 63 ∧
    (∀ k < size b.degs, |(termPlan c ex b e).1 * b.midZ k| < 2 ^ 63) ∧
    ∑ k ∈ range (size b.degs), |((termPlan c ex b e).1 * b.midZ k) >>> (termPlan c ex b e).2.1|
      ≤ (termPlan c ex b e).2.2.1 ∧
    ∑ k ∈ range (size b.degs), |((((termPlan c ex b e).1 * b.midZ k) >>> (termPlan c ex b e).2.1
      : ℤ) : ℝ) * 2 ^ e - w * cg k| ≤ (termPlan c ex b e).2.2.2 * 2 ^ e := by
  have hsumx := int_sum_le_norm b hc
  have habsx := int_abs_le_norm b hc
  have hterr := term_err c ex b w cg hc hw
  set wn := c.man.natAbs * b.norm with hwn
  set we := c.man.natAbs * b.err + (if ex then 0 else b.norm + b.err) with hwe
  have hcm : (c.man.natAbs : ℤ) = |c.man| := Int.natCast_natAbs _
  have hwnZ : (c.man.natAbs : ℤ) * b.norm = wn := by rw [hwn, Nat.cast_mul]
  have hwn62 : (wn : ℤ) < 2 ^ 62 := by exact_mod_cast hcn
  have hsum1 : ∑ k ∈ range (size b.degs), |c.man * b.midZ k| ≤ wn := by
    have e1 : ∑ k ∈ range (size b.degs), |c.man * b.midZ k| =
        |c.man| * ∑ k ∈ range (size b.degs), |b.midZ k| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    rw [e1, ← hwnZ, hcm]
    exact mul_le_mul_of_nonneg_left hsumx (abs_nonneg _)
  have hsumN : ∑ k ∈ range (size b.degs), (c.man * b.midZ k).natAbs ≤ wn := by
    have : ((∑ k ∈ range (size b.degs), (c.man * b.midZ k).natAbs : ℕ) : ℤ) ≤ wn := by
      rw [Nat.cast_sum]
      simpa only [Int.natCast_natAbs] using hsum1
    exact_mod_cast this
  have hT : termPlan c ex b e = if e ≤ c.exp + b.exp then
      (c.man * 2 ^ (c.exp + b.exp - e).toNat, 0, wn * 2 ^ (c.exp + b.exp - e).toNat,
        we * 2 ^ (c.exp + b.exp - e).toNat)
    else if (e - (c.exp + b.exp)).toNat < 63 then
      (c.man, (e - (c.exp + b.exp)).toNat,
        wn / 2 ^ (e - (c.exp + b.exp)).toNat + size b.degs,
        (we + 2 ^ (e - (c.exp + b.exp)).toNat - 1) / 2 ^ (e - (c.exp + b.exp)).toNat + size b.degs)
    else (0, 0, 0,
      (wn + we + 2 ^ (e - (c.exp + b.exp)).toNat - 1) / 2 ^ (e - (c.exp + b.exp)).toNat) := rfl
  rw [hT] at hpn ⊢
  by_cases h1 : e ≤ c.exp + b.exp
  · rw [if_pos h1] at hpn ⊢
    dsimp only at hpn ⊢
    set t := (c.exp + b.exp - e).toNat
    have het : c.exp + b.exp = e + t := by omega
    have h2t : (0 : ℤ) < 2 ^ t := by positivity
    have hpnZ : (wn : ℤ) * 2 ^ t < 2 ^ 62 := by exact_mod_cast hpn
    refine ⟨by norm_num, fun k hk => ?_, ?_, ?_⟩
    · calc |c.man * 2 ^ t * b.midZ k| = (c.man.natAbs : ℤ) * |b.midZ k| * 2 ^ t := by
            rw [hcm, abs_mul, abs_mul, abs_of_pos h2t]; ring
        _ ≤ (c.man.natAbs : ℤ) * b.norm * 2 ^ t := by gcongr; exact habsx k hk
        _ = (wn : ℤ) * 2 ^ t := by rw [hwnZ]
        _ < 2 ^ 63 := by linarith
    · simp only [Int.shiftRight_zero]
      calc ∑ k ∈ range (size b.degs), |c.man * 2 ^ t * b.midZ k|
          = (∑ k ∈ range (size b.degs), |c.man * b.midZ k|) * 2 ^ t := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos h2t]; ring
        _ ≤ (wn : ℤ) * 2 ^ t := by gcongr
        _ = ((wn * 2 ^ t : ℕ) : ℤ) := by push_cast; ring
    · simp only [Int.shiftRight_zero]
      calc ∑ k ∈ range (size b.degs), |((c.man * 2 ^ t * b.midZ k : ℤ) : ℝ) * 2 ^ e - w * cg k|
          = ∑ k ∈ range (size b.degs),
              |(c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k| :=
            Finset.sum_congr rfl fun k _ => by
              rw [het, zpow_add₀ two_ne_zero, zpow_natCast]
              congr 1
              push_cast
              ring
        _ ≤ we * 2 ^ (c.exp + b.exp) := hterr
        _ = ((we * 2 ^ t : ℕ) : ℝ) * 2 ^ e := by
            rw [het, zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring
  rw [if_neg h1] at hpn ⊢
  by_cases h2 : (e - (c.exp + b.exp)).toNat < 63
  · rw [if_pos h2] at hpn ⊢
    dsimp only at hpn ⊢
    set t := (e - (c.exp + b.exp)).toNat
    have het : e = c.exp + b.exp + t := by omega
    refine ⟨h2, fun k hk => ?_, ?_, ?_⟩
    · rw [abs_mul, ← hcm]
      calc (c.man.natAbs : ℤ) * |b.midZ k| ≤ c.man.natAbs * b.norm := by
            gcongr; exact habsx k hk
        _ < 2 ^ 63 := by rw [hwnZ]; linarith
    · have hN : ∑ k ∈ range (size b.degs), ((c.man * b.midZ k).natAbs / 2 ^ t + 1) ≤
          wn / 2 ^ t + size b.degs := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        exact Nat.add_le_add_right ((sum_div_le _ _ _ (Nat.two_pow_pos t)).trans
          (Nat.div_le_div_right hsumN)) _
      calc ∑ k ∈ range (size b.degs), |(c.man * b.midZ k) >>> t|
          ≤ ∑ k ∈ range (size b.degs), (((c.man * b.midZ k).natAbs / 2 ^ t + 1 : ℕ) : ℤ) :=
            Finset.sum_le_sum fun k _ => by
              rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_shiftRight_le _ t
        _ ≤ ((wn / 2 ^ t + size b.degs : ℕ) : ℤ) := by
            rw [← Nat.cast_sum]; exact_mod_cast hN
    · have hceil : ((we : ℕ) : ℝ) ≤ (((we + 2 ^ t - 1) / 2 ^ t : ℕ) : ℝ) * 2 ^ t := by
        exact_mod_cast le_ceil_mul we (2 ^ t) (Nat.two_pow_pos t)
      have hunit : (2 : ℝ) ^ e = 2 ^ (c.exp + b.exp) * 2 ^ t := by
        rw [het, zpow_add₀ two_ne_zero, zpow_natCast]
      have hq : (0 : ℝ) < 2 ^ (c.exp + b.exp) := zpow_pos (by norm_num) _
      calc ∑ k ∈ range (size b.degs), |(((c.man * b.midZ k) >>> t : ℤ) : ℝ) * 2 ^ e - w * cg k|
          ≤ ∑ k ∈ range (size b.degs), ((2 : ℝ) ^ e +
              |(c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k|) :=
            Finset.sum_le_sum fun k _ => by
              have := abs_shiftRight_sub_le (c.man * b.midZ k) t e
              rw [show e - (t : ℤ) = c.exp + b.exp by omega] at this
              push_cast at this
              calc _ = |((((c.man * b.midZ k) >>> t : ℤ) : ℝ) * 2 ^ e -
                    (c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp)) +
                    ((c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k)| := by
                    congr 1; ring
                _ ≤ _ := (abs_add_le _ _).trans (by linarith)
        _ = size b.degs * 2 ^ e + ∑ k ∈ range (size b.degs),
              |(c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ size b.degs * 2 ^ e + we * 2 ^ (c.exp + b.exp) := by linarith
        _ ≤ (((we + 2 ^ t - 1) / 2 ^ t + size b.degs : ℕ) : ℝ) * 2 ^ e := by
            rw [hunit]
            push_cast
            nlinarith [mul_le_mul_of_nonneg_right hceil hq.le]
  · rw [if_neg h2] at hpn ⊢
    dsimp only at hpn ⊢
    set t := (e - (c.exp + b.exp)).toNat
    have het : e = c.exp + b.exp + t := by omega
    refine ⟨by norm_num, fun k _ => by simp, by simp, ?_⟩
    simp only [zero_mul, Int.zero_shiftRight, Int.cast_zero, zero_sub, abs_neg, abs_mul]
    have hunit : (2 : ℝ) ^ e = 2 ^ (c.exp + b.exp) * 2 ^ t := by
      rw [het, zpow_add₀ two_ne_zero, zpow_natCast]
    have hq : (0 : ℝ) < 2 ^ (c.exp + b.exp) := zpow_pos (by norm_num) _
    have hceil : (((wn + we : ℕ)) : ℝ) ≤ (((wn + we + 2 ^ t - 1) / 2 ^ t : ℕ) : ℝ) * 2 ^ t := by
      exact_mod_cast le_ceil_mul (wn + we) (2 ^ t) (Nat.two_pow_pos t)
    have hsumR : ∑ k ∈ range (size b.degs), |(c.man : ℝ) * b.midZ k| ≤ wn := by
      have : ((∑ k ∈ range (size b.degs), |c.man * b.midZ k| : ℤ) : ℝ) ≤ ((wn : ℤ) : ℝ) := by
        exact_mod_cast hsum1
      push_cast at this
      exact this
    have h0 : ∑ k ∈ range (size b.degs), |w| * |cg k| ≤
        ((wn + we : ℕ) : ℝ) * 2 ^ (c.exp + b.exp) := by
      calc ∑ k ∈ range (size b.degs), |w| * |cg k|
          ≤ ∑ k ∈ range (size b.degs), (|(c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp)| +
              |(c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k|) :=
            Finset.sum_le_sum fun k _ => by
              rw [← abs_mul]
              have h2 := abs_sub_comm ((c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp)) (w * cg k)
              have h3 := abs_sub_abs_le_abs_sub (w * cg k)
                ((c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp))
              linarith
        _ = (∑ k ∈ range (size b.degs), |(c.man : ℝ) * b.midZ k|) * 2 ^ (c.exp + b.exp) +
              ∑ k ∈ range (size b.degs),
                |(c.man : ℝ) * b.midZ k * 2 ^ (c.exp + b.exp) - w * cg k| := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun k _ => by rw [abs_mul _ (2 ^ _), abs_of_pos hq]
        _ ≤ (wn : ℝ) * 2 ^ (c.exp + b.exp) + we * 2 ^ (c.exp + b.exp) :=
            add_le_add (mul_le_mul_of_nonneg_right hsumR hq.le) hterr
        _ = _ := by push_cast; ring
    calc ∑ k ∈ range (size b.degs), |w| * |cg k|
        ≤ ((wn + we : ℕ) : ℝ) * 2 ^ (c.exp + b.exp) := h0
      _ ≤ (((wn + we + 2 ^ t - 1) / 2 ^ t : ℕ) : ℝ) * 2 ^ e := by
          rw [hunit]
          nlinarith [mul_le_mul_of_nonneg_right hceil hq.le]

/-- A prepared term holds what the original held, in the same layout; its weight times its norm
fits in 62 bits, and it is the original weight or within one unit of its exponent. -/
theorem linPrep_spec (cb : Dy × Ball) (r : Dy × Bool × Ball) (h : linPrep cb = some r) (f)
    (hf : cb.2.Holds f) :
    r.2.2.Holds f ∧ r.2.2.degs = cb.2.degs ∧ r.1.man.natAbs * r.2.2.norm < 2 ^ 62 ∧
      |r.1.val - cb.1.val| ≤ if r.2.1 then 0 else 2 ^ r.1.exp := by
  unfold linPrep at h
  split_ifs at h with h1
  · cases h
    exact ⟨hf, rfl, h1, by simp⟩
  · dsimp only at h
    rcases hr : reduce cb.2 (62 - (Nat.log2 (roundDy cb.1).1.man.natAbs + 1)) with _ | b1
    · rw [hr] at h; simp at h
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hh, hn, hdg⟩ := reduce_holds _ _ _ hr f hf
    refine ⟨hh, hdg, ?_, ?_⟩
    · set L := Nat.log2 (roundDy cb.1).1.man.natAbs
      have ha : (roundDy cb.1).1.man.natAbs < 2 ^ (L + 1) := Nat.lt_log2_self
      by_cases hL : L + 1 ≤ 62
      · calc _ < 2 ^ (L + 1) * 2 ^ (62 - (L + 1)) := Nat.mul_lt_mul'' ha hn
          _ = 2 ^ 62 := by rw [← pow_add]; congr 1; omega
      · have h0 : b1.norm = 0 := by
          have : 62 - (L + 1) = 0 := by omega
          rw [this] at hn; omega
        simp [h0]
    · obtain ⟨t, ht⟩ : ∃ t, t = Nat.log2 cb.1.man.natAbs + 1 - 31 := ⟨_, rfl⟩
      have hR : roundDy cb.1 = (⟨cb.1.man >>> t, cb.1.exp + t⟩, t != 0) := by rw [ht]; rfl
      simp only [hR]
      by_cases ht0 : t = 0
      · subst ht0
        simp [Dy.val]
      · have hb : (!(t != 0)) = false := by simp [ht0]
        rw [hb, if_neg (by simp)]
        have := abs_shiftRight_sub_le cb.1.man t (cb.1.exp + t)
        rw [show cb.1.exp + (t : ℤ) - t = cb.1.exp by ring] at this
        exact this

theorem linPlans_get (ts : Array (Dy × Bool × Ball)) (e : ℤ) (t : ℕ) (ht : t < ts.size) :
    (linPlans ts e)[t]! = termPlan (ts.getD t default).1 (ts.getD t default).2.1
      (ts.getD t default).2.2 e := by
  rw [getElem!_pos (linPlans ts e) t (by simpa [linPlans] using ht), getD_of_lt ts t ht]
  simp [linPlans]

theorem linDegsB_eq (ts : Array (Dy × Ball)) (ts' : Array (Dy × Bool × Ball))
    (hsz : ts'.size = ts.size)
    (hd : ∀ t (h1 : t < ts.size) (h2 : t < ts'.size), ts'[t].2.2.degs = ts[t].2.degs) :
    linDegsB ts' = Nat.fold ts.size (fun t h acc => join acc ts[t].2.degs) #[] := by
  rw [linDegsB, Nat.fold_congr hsz]
  congr
  funext t h acc
  rw [hd t h]

/-- `lin` holds the linear combination (with `fs` indexed by numbers).

Proof steps:
* The prepared terms and their plans
* The ghosts
* The plans' norms and multipliers
* The scatter -/
theorem lin_holds' (ts : Array (Dy × Ball)) (fs : ℕ → (ℕ → ℝ) → ℝ)
    (hf : ∀ t (ht : t < ts.size), ts[t].2.Holds (fs t)) (b' : Ball) (h : lin ts = some b') :
    b'.Holds (fun z => ∑ t ∈ range ts.size, (ts.getD t default).1.val * fs t z) ∧
      b'.degs = Nat.fold ts.size (fun t h acc => join acc ts[t].2.degs) #[] := by
  unfold lin at h
  rcases hm : ts.mapM linPrep with _ | ts'
  · rw [hm] at h; exact absurd h (by simp)
  rw [hm] at h
  change linCore ts' (linDegsB ts') (linExpB ts') = some b' at h
  obtain ⟨hsz, hR⟩ := array_mapM_some linPrep (fun cb r => ∀ f, cb.2.Holds f →
      r.2.2.Holds f ∧ r.2.2.degs = cb.2.degs ∧ r.1.man.natAbs * r.2.2.norm < 2 ^ 62 ∧
        |r.1.val - cb.1.val| ≤ if r.2.1 then 0 else 2 ^ r.1.exp)
    (fun cb r h f hf => linPrep_spec cb r h f hf) ts ts' hm
  have hdegs := linDegsB_eq ts ts' hsz fun t h1 h2 => (hR t h1 h2 (fs t) (hf t h1)).2.1
  set degs := linDegsB ts'
  set e := linExpB ts'
  set P : ℕ → Dy × Bool × Ball := fun t => ts'.getD t default
  set w : ℕ → ℝ := fun t => (ts.getD t default).1.val
  set plan : ℕ → ℤ × ℕ × ℕ × ℕ := fun t => termPlan (P t).1 (P t).2.1 (P t).2.2 e
  have hRt : ∀ t < ts'.size, (P t).2.2.Holds (fs t) ∧ (P t).2.2.degs = (ts.getD t default).2.degs ∧
      (P t).1.man.natAbs * (P t).2.2.norm < 2 ^ 62 ∧
      |(P t).1.val - w t| ≤ if (P t).2.1 then 0 else 2 ^ (P t).1.exp := by
    intro t ht
    have ht' : t < ts.size := hsz ▸ ht
    have := hR t ht' ht (fs t) (hf t ht')
    simp only [P, w, getD_of_lt ts' t ht, getD_of_lt ts t ht']
    exact this
  have hdom : ∀ t < ts'.size,
      (P t).2.2.degs.size ≤ degs.size ∧ ∀ i, deg (P t).2.2.degs i ≤ deg degs i :=
    fun t ht => by simp only [P, getD_of_lt ts' t ht]; exact linDegs_le' ts' t ht
  have hex : ∀ t, ∃ c : ℕ → ℝ, t < ts'.size → Encl (P t).2.2 c ∧
      ∀ z, fs t z = evalL (P t).2.2.degs.toList c 0 z := by
    intro t
    by_cases ht : t < ts'.size
    · obtain ⟨c, hc, hfc⟩ := (hRt t ht).1
      exact ⟨c, fun _ => ⟨hc, hfc⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose cg hcg using hex
  unfold linCore at h
  dsimp only at h
  split_ifs at h with hok
  all_goals try exact Option.noConfusion h
  obtain ⟨hnorm, hall⟩ := hok
  have hpl : ∀ t < ts'.size, (linPlans ts' e)[t]! = plan t := fun t ht => linPlans_get ts' e t ht
  have hnormN : ∑ t ∈ range ts'.size, (plan t).2.2.1 < 2 ^ 62 := by
    have h1 : Nat.fold ts'.size (fun t _ acc => acc + (linPlans ts' e)[t]!.2.2.1) 0 =
        ∑ t ∈ range ts'.size, (linPlans ts' e)[t]!.2.2.1 := by
      exact_mod_cast fold_add_sum_nat ts'.size fun t => (linPlans ts' e)[t]!.2.2.1
    have h2 : ∑ t ∈ range ts'.size, (linPlans ts' e)[t]!.2.2.1 =
        ∑ t ∈ range ts'.size, (plan t).2.2.1 :=
      Finset.sum_congr rfl fun t ht => by rw [hpl t (Finset.mem_range.mp ht)]
    rw [h1, h2] at hnorm; exact hnorm
  have hnormZ : ∑ t ∈ range ts'.size, ((plan t).2.2.1 : ℤ) < 2 ^ 62 := by exact_mod_cast hnormN
  have hpn : ∀ t < ts'.size, (plan t).2.2.1 < 2 ^ 62 := fun t ht =>
    lt_of_le_of_lt (Finset.single_le_sum (f := fun t => (plan t).2.2.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)) hnormN
  have hmul : ∀ t < ts'.size, (plan t).1.natAbs < 2 ^ 62 := fun t ht => by
    have h1 : decide ((linPlans ts' e)[t]!.1.natAbs < 2 ^ 62) = true :=
      (nat_all_iff _ _).mp hall t ht
    rw [hpl t ht] at h1
    exact of_decide_eq_true h1
  have hTP := fun t (ht : t < ts'.size) => termPlan_spec (P t).1 (P t).2.1 (P t).2.2 e (w t) (cg t)
    (hcg t ht).1 (hRt t ht).2.2.1 (hRt t ht).2.2.2 (hpn t ht)
  have hm64 : ∀ t < ts'.size, ((plan t).1.toInt64).toInt = (plan t).1 := fun t ht => by
    have := hmul t ht
    exact Word.toInt_toInt64 _ (by omega) (by omega)
  set s := (range ts'.size).sigma fun t => range (size (P t).2.2.degs)
  set idx : (Σ _ : ℕ, ℕ) → ℕ := fun x => linIdx degs (P x.1).2.2.degs x.2
  set v : (Σ _ : ℕ, ℕ) → ℤ := fun x => ((plan x.1).1 * (P x.1).2.2.midZ x.2) >>> (plan x.1).2.1
  set g : (Σ _ : ℕ, ℕ) → ℝ := fun x => w x.1 * cg x.1 x.2
  set F : (ℕ → ℝ) → ℝ := fun z => ∑ t ∈ range ts.size, (ts.getD t default).1.val * fs t z
  have main : ∀ o : Array ℕ, o.size = size degs →
      Rep o (fun T => ∑ t ∈ range ts'.size, ∑ k ∈ range (size (P t).2.2.degs),
        if T = linIdx degs (P t).2.2.degs k then ((plan t).1 * (P t).2.2.midZ k) >>> (plan t).2.1
        else 0) →
      (Ball.mk degs e o (l1w o)
        (Nat.fold ts'.size (fun t _ acc => acc + (linPlans ts' e)[t]!.2.2.2) 0)).Holds F := by
    intro o hos hor
    have hsc := scatter_holds s degs e o
      (Nat.fold ts'.size (fun t _ acc => acc + (linPlans ts' e)[t]!.2.2.2) 0) idx v g hos
      (fun x hx => by
        obtain ⟨ht, hk⟩ := Finset.mem_sigma.mp hx
        have ht' := Finset.mem_range.mp ht
        exact (linIdx_spec degs _ (hdom _ ht').1 (hdom _ ht').2).1 _ (Finset.mem_range.mp hk))
      (hor.congr fun T => by rw [Finset.sum_sigma]; try rfl)
      (by
        rw [Finset.sum_sigma]
        calc ∑ t ∈ range ts'.size, ∑ k ∈ range (size (P t).2.2.degs), |v ⟨t, k⟩|
            ≤ ∑ t ∈ range ts'.size, ((plan t).2.2.1 : ℤ) :=
              Finset.sum_le_sum fun t ht => (hTP t (Finset.mem_range.mp ht)).2.2.1
          _ < 2 ^ 63 := by linarith)
      (by
        rw [Finset.sum_sigma]
        have hE : ((Nat.fold ts'.size (fun t _ acc => acc + (linPlans ts' e)[t]!.2.2.2) 0 : ℕ)
            : ℝ) = ∑ t ∈ range ts'.size, ((plan t).2.2.2 : ℝ) := by
          have h1 : Nat.fold ts'.size (fun t _ acc => acc + (linPlans ts' e)[t]!.2.2.2) 0 =
              ∑ t ∈ range ts'.size, (linPlans ts' e)[t]!.2.2.2 := by
            exact_mod_cast fold_add_sum_nat ts'.size fun t => (linPlans ts' e)[t]!.2.2.2
          rw [h1, Nat.cast_sum]
          exact Finset.sum_congr rfl fun t ht => by rw [hpl t (Finset.mem_range.mp ht)]
        rw [hE, Finset.sum_mul]
        exact Finset.sum_le_sum fun t ht => (hTP t (Finset.mem_range.mp ht)).2.2.2)
    refine hsc.1.congr fun z => ?_
    rw [Finset.sum_sigma]
    simp only [F]
    rw [← hsz]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    rw [(hcg t ht').2 z, ← (linIdx_spec degs _ (hdom t ht').1 (hdom t ht').2).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [g, w, idx]; ring
  have key := fold_invariant (fun m (o : Array ℕ) => o.size = size degs ∧
      Rep o (fun T => ∑ t ∈ range m, ∑ k ∈ range (size (P t).2.2.degs),
        if T = linIdx degs (P t).2.2.degs k then ((plan t).1 * (P t).2.2.midZ k) >>> (plan t).2.1
        else 0))
    ts'.size (fun t _ o => if (linPlans ts' e)[t]!.1 = 0 then o
      else addInto o degs (linPlans ts' e)[t]!.1.toInt64 (linPlans ts' e)[t]!.2.1 ts'[t].2.2)
    (Array.replicate (size degs) Word.zero)
    ⟨by simp, (rep_replicate _).congr fun T => by simp⟩
    fun t ht o ⟨h1, h2⟩ => by
      have hP : ts'[t] = P t := (getD_of_lt ts' t ht).symm
      try dsimp only
      rw [hpl t ht, hP]
      split_ifs with h0
      · refine ⟨h1, h2.congr fun T => ?_⟩
        rw [Finset.sum_range_succ, h0]; simp
      · have hTPt := hTP t ht
        obtain ⟨hs', hr'⟩ := addInto_spec o degs (plan t).1.toInt64 (plan t).2.1 (P t).2.2 _ h2
          (Nat.lt_trans hTPt.1 (by norm_num)) (fun k hk => by rw [hm64 t ht]; exact hTPt.2.1 k hk)
        refine ⟨hs'.trans h1, hr'.congr fun T => ?_⟩
        rw [Finset.sum_range_succ, hm64 t ht]
  obtain ⟨hh, -, hdg⟩ := reduce_holds _ _ _ h F (main _ key.1 key.2)
  exact ⟨hh, hdg.trans hdegs⟩

/-- `lin` holds the linear combination of what its terms hold, in the joined layout. -/
theorem lin_holds (ts : Array (Dy × Ball)) (fs : Fin ts.size → (ℕ → ℝ) → ℝ)
    (hf : ∀ t : Fin ts.size, ts[t].2.Holds (fs t)) (b' : Ball) (h : lin ts = some b') :
    b'.Holds (fun z => ∑ t : Fin ts.size, ts[t].1.val * fs t z) ∧
      b'.degs = Nat.fold ts.size (fun t h acc => join acc ts[t].2.degs) #[] := by
  set fs' : ℕ → (ℕ → ℝ) → ℝ := fun t => if h : t < ts.size then fs ⟨t, h⟩ else fun _ => 0
  obtain ⟨hh, hd⟩ := lin_holds' ts fs'
    (fun t ht => by simp only [fs', dif_pos ht]; exact hf ⟨t, ht⟩) b' h
  refine ⟨hh.congr fun z => ?_, hd⟩
  rw [← Fin.sum_univ_eq_sum_range (fun t => (ts.getD t default).1.val * fs' t z)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [fs', dif_pos t.2, getD_of_lt ts t t.2]
  rfl

theorem add_holds (a b c : Ball) (f g : (ℕ → ℝ) → ℝ) (ha : a.Holds f) (hb : b.Holds g)
    (h : add a b = some c) :
    c.Holds (fun z => f z + g z) ∧ c.degs = join (join #[] a.degs) b.degs := by
  obtain ⟨hh, hd⟩ := lin_holds' #[(⟨1, 0⟩, a), (⟨1, 0⟩, b)] (fun t => if t = 0 then f else g)
    (fun t ht => by
      rcases t with _ | _ | t
      · exact ha
      · exact hb
      · simp at ht) c h
  refine ⟨hh.congr fun z => ?_, by rw [hd]; rfl⟩
  simp [Finset.sum_range_succ, Dy.val]

theorem sub_holds (a b c : Ball) (f g : (ℕ → ℝ) → ℝ) (ha : a.Holds f) (hb : b.Holds g)
    (h : sub a b = some c) :
    c.Holds (fun z => f z - g z) ∧ c.degs = join (join #[] a.degs) b.degs := by
  obtain ⟨hh, hd⟩ := lin_holds' #[(⟨1, 0⟩, a), (⟨-1, 0⟩, b)] (fun t => if t = 0 then f else g)
    (fun t ht => by
      rcases t with _ | _ | t
      · exact ha
      · exact hb
      · simp at ht) c h
  refine ⟨hh.congr fun z => ?_, by rw [hd]; rfl⟩
  simp [Finset.sum_range_succ, Dy.val]; ring

theorem scale_holds (d : Dy) (b c : Ball) (f : (ℕ → ℝ) → ℝ) (hb : b.Holds f)
    (h : scale d b = some c) :
    c.Holds (fun z => d.val * f z) ∧ c.degs = join #[] b.degs := by
  obtain ⟨hh, hd⟩ := lin_holds' #[(d, b)] (fun _ => f)
    (fun t ht => by
      rcases t with _ | t
      · exact hb
      · simp at ht) c h
  refine ⟨hh.congr fun z => ?_, by rw [hd]; rfl⟩
  simp

end Ball

end Nieuwland.HigherDimensions.Arith
