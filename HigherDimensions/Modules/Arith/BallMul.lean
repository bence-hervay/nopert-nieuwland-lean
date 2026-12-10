import HigherDimensions.Modules.Arith.BallLin

/-!
# Fixed-point balls: products, shifts of all variables, negation

Soundness of `Code/Ball.lean`, part 6: `mul` (`mul_holds`), `shiftAll` (`shiftAll_holds`) and
`neg` (`neg_holds`).
-/

/-! ## Products -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout Poly

namespace Ball

theorem mulBits_le (a b : ℕ) : (mulBits a b).1 + (mulBits a b).2 ≤ 62 := by
  unfold mulBits; split_ifs <;> simp only <;> omega

theorem dom3_pads (a b : Array ℕ) :
    Dom3 (pad a (max a.size b.size)).toList (pad b (max a.size b.size)).toList
      (Layout.add (pad a (max a.size b.size)) (pad b (max a.size b.size))).toList :=
  dom3_mul ⟨a, 0, #[]⟩ ⟨b, 0, #[]⟩

/-- The product of balls whose norms' product fits holds the product.

Proof steps:
* The exact products of the words
* The scatter over pairs -/
theorem mulCore_holds (p q r : Ball) (f g : (ℕ → ℝ) → ℝ) (hp : p.Holds f) (hq : q.Holds g)
    (hpq : p.norm * q.norm < 2 ^ 62) (h : mulCore p q = some r) :
    r.Holds (fun z => f z * g z) ∧
      r.degs = Layout.add (pad p.degs (max p.degs.size q.degs.size))
        (pad q.degs (max p.degs.size q.degs.size)) := by
  unfold mulCore at h
  dsimp only at h
  set dp := pad p.degs (max p.degs.size q.degs.size)
  set dq := pad q.degs (max p.degs.size q.degs.size)
  set dr := Layout.add dp dq
  obtain ⟨cp, hcp, hfp⟩ := hp
  obtain ⟨cq, hcq, hfq⟩ := hq
  have hdom : Dom3 dp.toList dq.toList dr.toList := dom3_pads p.degs q.degs
  have hsp : size dp = size p.degs := size_pad_eq _ _
  have hsq : size dq = size q.degs := size_pad_eq _ _
  have hP : (0 : ℝ) < 2 ^ p.exp := zpow_pos (by norm_num) _
  have hQ : (0 : ℝ) < 2 ^ q.exp := zpow_pos (by norm_num) _
  set V : ℕ → ℕ → ℤ := fun k₁ k₂ => if p.get k₁ = 0 then 0 else (p.get k₁ * q.get k₂).toInt
  have hV : ∀ k₁ < size p.degs, ∀ k₂ < size q.degs, V k₁ k₂ = p.midZ k₁ * q.midZ k₂ := by
    intro k₁ hk₁ k₂ hk₂
    simp only [V]
    split_ifs with h0
    · simp [midZ, h0]
    · have hb : |(p.get k₁).toInt * (q.get k₂).toInt| < 2 ^ 63 := by
        have h1 := int_abs_le_norm p hcp k₁ hk₁
        have h2 := int_abs_le_norm q hcq k₂ hk₂
        have h3 : ((p.norm * q.norm : ℕ) : ℤ) < 2 ^ 62 := by exact_mod_cast hpq
        rw [abs_mul]
        calc |(p.get k₁).toInt| * |(q.get k₂).toInt| ≤ (p.norm : ℤ) * q.norm :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ < 2 ^ 63 := by push_cast at h3; linarith
      exact (Word.toInt_mul_of _ _ hb).trans rfl
  have hF : ∀ T u, ∀ k, q.get k = 0 →
      (if T = (remap dp dr).getD u 0 + (remap dq dr).getD k 0 then V u k else 0) = 0 := by
    intro T u k hk
    simp [V, hk]
  obtain ⟨hs0, hr0⟩ := rep_mulLoop p q (remap dp dr) (remap dq dr) (nonzeros q (size dq) 0 #[]) V
    (fun k₁ k₂ h => by simp only [V, if_pos h]) (fun k₁ k₂ h => by simp only [V, if_neg h])
    (size dp) 0 (Array.replicate (size dr) Word.zero) (fun _ => 0) (rep_replicate _)
  set s := range (size p.degs) ×ˢ range (size q.degs)
  set idx : ℕ × ℕ → ℕ := fun x => remapL dp.toList dr.toList x.1 + remapL dq.toList dr.toList x.2
  set v : ℕ × ℕ → ℤ := fun x => p.midZ x.1 * q.midZ x.2
  set gh : ℕ × ℕ → ℝ := fun x => cp x.1 * cq x.2
  have hk1 : ∀ k < size p.degs, k < sizeL dp.toList := fun k hk => by
    show k < size dp; rw [hsp]; exact hk
  have hk2 : ∀ k < size q.degs, k < sizeL dq.toList := fun k hk => by
    show k < size dq; rw [hsq]; exact hk
  set E := p.err * q.norm + p.norm * q.err + p.err * q.err
  have hsc := scatter_holds s dr (p.exp + q.exp) _ E idx v gh
    (by rw [hs0]; simp)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      exact (remapL_mul dr.toList _ _ hdom x.1 x.2 (hk1 _ (Finset.mem_range.mp h1))
        (hk2 _ (Finset.mem_range.mp h2)) fun _ => 0).1)
    (hr0.congr fun T => by
      rw [zero_add, Finset.sum_product, ← hsp]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' : u < size p.degs := hsp ▸ Finset.mem_range.mp hu
      rw [sum_nonzeros q _ (hF T (0 + u)) (size dq) 0 #[]]
      simp only [Array.size_empty, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [← hsq]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < size q.degs := hsq ▸ Finset.mem_range.mp hk
      rw [remap_getD _ _ _ (hk1 u hu'), remap_getD _ _ _ (hk2 k hk'), hV u hu' k hk'])
    (by
      rw [Finset.sum_product]
      calc ∑ k₁ ∈ range (size p.degs), ∑ k₂ ∈ range (size q.degs), |v (k₁, k₂)|
          = (∑ k₁ ∈ range (size p.degs), |p.midZ k₁|) *
              ∑ k₂ ∈ range (size q.degs), |q.midZ k₂| := by
            rw [Finset.sum_mul_sum]; simp only [v, abs_mul]
        _ ≤ (p.norm : ℤ) * q.norm :=
            mul_le_mul (int_sum_le_norm p hcp) (int_sum_le_norm q hcq)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ < 2 ^ 63 := by
            have h3 : ((p.norm * q.norm : ℕ) : ℤ) < 2 ^ 62 := by exact_mod_cast hpq
            push_cast at h3; linarith)
    (by
      rw [Finset.sum_product]
      have hpt : ∀ k₁ k₂, |((v (k₁, k₂) : ℤ) : ℝ) * 2 ^ (p.exp + q.exp) - gh (k₁, k₂)| ≤
          |(p.midZ k₁ : ℝ) * 2 ^ p.exp - cp k₁| * |(q.midZ k₂ : ℝ) * 2 ^ q.exp| +
            |cp k₁| * |(q.midZ k₂ : ℝ) * 2 ^ q.exp - cq k₂| := by
        intro k₁ k₂
        have e : ((v (k₁, k₂) : ℤ) : ℝ) * 2 ^ (p.exp + q.exp) - gh (k₁, k₂) =
            ((p.midZ k₁ : ℝ) * 2 ^ p.exp - cp k₁) * ((q.midZ k₂ : ℝ) * 2 ^ q.exp) +
              cp k₁ * ((q.midZ k₂ : ℝ) * 2 ^ q.exp - cq k₂) := by
          simp only [v, gh]; push_cast; rw [zpow_add₀ two_ne_zero]; ring
        rw [e, ← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      have hA := hcp.2
      have hB : ∑ k ∈ range (size q.degs), |(q.midZ k : ℝ) * 2 ^ q.exp| ≤ q.norm * 2 ^ q.exp := by
        have := real_sum_le_norm q hcq
        calc ∑ k ∈ range (size q.degs), |(q.midZ k : ℝ) * 2 ^ q.exp|
            = (∑ k ∈ range (size q.degs), |(q.midZ k : ℝ)|) * 2 ^ q.exp := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_pos hQ]
          _ ≤ q.norm * 2 ^ q.exp := by gcongr
      have hC := sum_abs_ghost_le p hcp
      have hD := hcq.2
      calc ∑ k₁ ∈ range (size p.degs), ∑ k₂ ∈ range (size q.degs),
            |((v (k₁, k₂) : ℤ) : ℝ) * 2 ^ (p.exp + q.exp) - gh (k₁, k₂)|
          ≤ ∑ k₁ ∈ range (size p.degs), ∑ k₂ ∈ range (size q.degs),
              (|(p.midZ k₁ : ℝ) * 2 ^ p.exp - cp k₁| * |(q.midZ k₂ : ℝ) * 2 ^ q.exp| +
                |cp k₁| * |(q.midZ k₂ : ℝ) * 2 ^ q.exp - cq k₂|) :=
            Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hpt k₁ k₂
        _ = (∑ k ∈ range (size p.degs), |(p.midZ k : ℝ) * 2 ^ p.exp - cp k|) *
              (∑ k ∈ range (size q.degs), |(q.midZ k : ℝ) * 2 ^ q.exp|) +
            (∑ k ∈ range (size p.degs), |cp k|) *
              (∑ k ∈ range (size q.degs), |(q.midZ k : ℝ) * 2 ^ q.exp - cq k|) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_add_distrib]
        _ ≤ (p.err * 2 ^ p.exp) * (q.norm * 2 ^ q.exp) +
              ((p.norm + p.err) * 2 ^ p.exp) * (q.err * 2 ^ q.exp) := by
            gcongr <;> first | assumption | exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        _ = (E : ℝ) * 2 ^ (p.exp + q.exp) := by
            simp only [E]; push_cast; rw [zpow_add₀ two_ne_zero]; ring)
  have hmain := hsc.1.congr (g := fun z => f z * g z) fun z => by
    rw [hfp z, hfq z, Finset.sum_product]
    rw [← evalL_append_zeros p.degs.toList (max p.degs.size q.degs.size - p.degs.size),
      ← evalL_append_zeros q.degs.toList (max p.degs.size q.degs.size - q.degs.size),
      ← pad_toList, ← pad_toList, evalL_flat, evalL_flat, Finset.sum_mul_sum]
    rw [show sizeL dp.toList = size p.degs from hsp, show sizeL dq.toList = size q.degs from hsq]
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have h := (remapL_mul dr.toList _ _ hdom k₁ k₂ (hk1 _ (Finset.mem_range.mp hk₁))
      (hk2 _ (Finset.mem_range.mp hk₂)) z).2
    simp only [gh, idx, h, Nat.zero_add]
    ring
  obtain ⟨hh, -, hdg⟩ := reduce_holds _ _ _ h _ hmain
  exact ⟨hh, hdg⟩

/-- `mul` holds the product, in the layout of `Poly.mul`. -/
theorem mul_holds (p q r : Ball) (f g : (ℕ → ℝ) → ℝ) (hp : p.Holds f) (hq : q.Holds g)
    (h : mul p q = some r) :
    r.Holds (fun z => f z * g z) ∧
      r.degs = Layout.add (pad p.degs (max p.degs.size q.degs.size))
        (pad q.degs (max p.degs.size q.degs.size)) := by
  unfold mul at h
  simp only [Option.bind_eq_bind] at h
  set bs := mulBits (Nat.log2 p.norm + 1) (Nat.log2 q.norm + 1) with hbsdef
  have hbs : bs.1 + bs.2 ≤ 62 := mulBits_le _ _
  rcases hp' : reduce p bs.1 with _ | p'
  · simp [hp'] at h
  simp only [hp', Option.bind_some] at h
  rcases hq' : reduce q bs.2 with _ | q'
  · simp [hq'] at h
  simp only [hq', Option.bind_some] at h
  have h2 : mulCore p' q' = some r := h
  obtain ⟨hp1, hp2, hp3⟩ := reduce_holds _ _ _ hp' f hp
  obtain ⟨hq1, hq2, hq3⟩ := reduce_holds _ _ _ hq' g hq
  have hpq : p'.norm * q'.norm < 2 ^ 62 :=
    calc p'.norm * q'.norm < 2 ^ bs.1 * 2 ^ bs.2 := Nat.mul_lt_mul'' hp2 hq2
      _ = 2 ^ (bs.1 + bs.2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ 62 := Nat.pow_le_pow_right (by norm_num) hbs
  have := mulCore_holds p' q' r f g hp1 hq1 hpq h2
  rw [hp3, hq3] at this
  exact this

end Ball

end Nieuwland.HigherDimensions.Arith

/-! ## Shifting all variables, negation -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout Poly

theorem deg_set_pad (degs : Array ℕ) (i j : ℕ) :
    deg ((pad degs (i + 1)).set! i (deg degs i)) j = deg degs j := by
  have hs : i < (pad degs (i + 1)).size := by rw [size_pad]; omega
  by_cases hij : i = j
  · subst hij
    simp only [deg, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_self_of_lt hs, Option.getD_some]
  · rw [← deg_pad degs (i + 1) j]
    simp only [deg, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_ne hij]

namespace Ball

/-- `shiftAll` substitutes `c_j + h_j z_j` for every variable `z_j`, `j < cs.size` (`h_j = 1`
beyond `hs`), keeping every variable's degree. -/
theorem shiftAll_holds (b : Ball) (cs hs : Array Dy) (b' : Ball) (h : shiftAll b cs hs = some b')
    (f : (ℕ → ℝ) → ℝ) (hf : b.Holds f) :
    b'.Holds (fun z => f (fun j => if j < cs.size then (cs.getD j default).val +
      (hs.getD j ⟨1, 0⟩).val * z j else z j)) ∧ ∀ j, deg b'.degs j = deg b.degs j := by
  have key := fold_invariant (fun m (acc : Option Ball) => ∀ b'', acc = some b'' →
      b''.Holds (fun z => f (fun j => if j < m then (cs.getD j default).val +
        (hs.getD j ⟨1, 0⟩).val * z j else z j)) ∧ ∀ j, deg b''.degs j = deg b.degs j)
    cs.size (fun i h acc => acc.bind fun b => shiftVar b i cs[i] (hs.getD i ⟨1, 0⟩)) (some b)
    (fun b'' hb => by
      cases hb
      refine ⟨hf.congr fun z => ?_, fun j => rfl⟩
      simp)
    fun m hm acc ih b'' hacc => by
      rcases acc with _ | b1
      · exact absurd hacc (by simp)
      · have h1 : shiftVar b1 m cs[m] (hs.getD m ⟨1, 0⟩) = some b'' := hacc
        obtain ⟨ih1, ih2⟩ := ih b1 rfl
        obtain ⟨hh, hd⟩ := shiftVar_holds b1 m _ _ b'' h1 _ ih1
        refine ⟨hh.congr fun z => ?_, fun j => by rw [hd, deg_set_pad, ih2]⟩
        congr 1
        funext j
        by_cases hj : j < m
        · simp [hj, Function.update_of_ne (Nat.ne_of_lt hj), show j < m + 1 by omega]
        · by_cases hjm : j = m
          · subst hjm
            simp [getD_of_lt cs j hm]
          · simp [hj, hjm, Function.update_of_ne hjm, show ¬ j < m + 1 by omega]
  exact key b' h

theorem neg_midZ (b : Ball) (k : ℕ) (hk : |b.midZ k| < 2 ^ 63) :
    ({ b with mid := b.mid.map fun w => Word.enc (-Word.dec w) } : Ball).midZ k = -b.midZ k := by
  have h := Word.getD_map b.mid (fun w => Word.enc (-Word.dec w)) k Word.zero Word.zero
    (by show Word.enc (-Word.dec Word.zero) = Word.zero; decide)
  show (Word.dec ((b.mid.map fun w => Word.enc (-Word.dec w)).getD k Word.zero)).toInt = _
  rw [h]
  show (Word.dec (Word.enc (-Word.dec (b.mid.getD k Word.zero)))).toInt = _
  rw [Word.dec_enc, Int64.toInt_neg]
  show (-b.midZ k).bmod (2 ^ 64) = -b.midZ k
  have := abs_lt.mp hk
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- A ball with the negated midpoint (and the same layout, exponent, norm, and error) holds the
negated function. -/
theorem holds_of_neg_mid (b b2 : Ball) (hd : b2.degs = b.degs) (he : b2.exp = b.exp)
    (hn : b2.norm = b.norm) (hr : b2.err = b.err)
    (hm : ∀ k < size b.degs, b2.midZ k = -b.midZ k) (f : (ℕ → ℝ) → ℝ) (hf : b.Holds f) :
    b2.Holds (fun z => -f z) := by
  obtain ⟨c, hc, hfc⟩ := hf
  refine ⟨fun k => -c k, ⟨?_, ?_⟩, fun z => ?_⟩
  · rw [hd, hn]
    calc ∑ k ∈ range (size b.degs), (b2.midZ k).natAbs
        = ∑ k ∈ range (size b.degs), (b.midZ k).natAbs :=
          Finset.sum_congr rfl fun k hk => by rw [hm k (Finset.mem_range.mp hk), Int.natAbs_neg]
      _ ≤ b.norm := hc.1
  · rw [hd, he, hr]
    calc ∑ k ∈ range (size b.degs), |(b2.midZ k : ℝ) * 2 ^ b.exp - -c k|
        = ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ) * 2 ^ b.exp - c k| :=
          Finset.sum_congr rfl fun k hk => by
            rw [hm k (Finset.mem_range.mp hk), ← abs_neg]
            congr 1
            push_cast; ring
      _ ≤ b.err * 2 ^ b.exp := hc.2
  · show -f z = evalL b2.degs.toList (fun k => -c k) 0 z
    rw [hd, hfc z, evalL_flat, evalL_flat, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The negation holds the negated function, in the same layout. -/
theorem neg_holds (b b' : Ball) (h : neg b = some b') (f : (ℕ → ℝ) → ℝ) (hf : b.Holds f) :
    b'.Holds (fun z => -f z) ∧ b'.degs = b.degs := by
  unfold neg at h
  by_cases hn : b.norm < 2 ^ 63
  · rw [if_pos hn] at h
    cases h
    obtain ⟨c, hc, -⟩ := id hf
    exact ⟨holds_of_neg_mid b { b with mid := b.mid.map fun w => Word.enc (-Word.dec w) }
      rfl rfl rfl rfl (fun k hk => neg_midZ b k
        (lt_of_le_of_lt (int_abs_le_norm b hc k hk) (by exact_mod_cast hn))) f hf, rfl⟩
  · rw [if_neg hn] at h
    exact absurd h (by simp)

end Ball

end Nieuwland.HigherDimensions.Arith
