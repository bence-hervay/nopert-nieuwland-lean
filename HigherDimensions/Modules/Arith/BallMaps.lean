import HigherDimensions.Modules.Arith.BallScatter

/-!
# Fixed-point balls: substitutions in one variable

Soundness of `Code/Ball.lean`, part 4: `fibreMap` (a matrix in one variable with rounded
weights, `fibreMap_holds`), `halfShift` (`halfShift_holds`) and `shiftVar` (`shiftVar_holds`).
-/

/-! ## The kernel: a matrix in one variable -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout Poly

/-- The three coordinates of an index of `pre ++ d :: post`. -/
theorem decomp3 (w D S : ℕ) : (w / S / D * D + w / S % D) * S + w % S = w := by
  rw [Nat.div_add_mod', Nat.div_add_mod']

theorem decomp3_lt (w A D S : ℕ) (hw : w < A * (D * S)) : w / S / D < A := by
  have hS : 0 < S := Nat.pos_of_ne_zero fun h => by simp [h] at hw
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => by simp [h] at hw
  rw [Nat.div_lt_iff_lt_mul hD, Nat.div_lt_iff_lt_mul hS]
  calc w < A * (D * S) := hw
    _ = A * D * S := by ring

/-- A monomial of `pre ++ d :: post` is the product of its parts. -/
theorem monoL_split (post : List ℕ) (d : ℕ) : ∀ (pre : List ℕ) (a j r : ℕ), a < sizeL pre →
    j ≤ d → r < sizeL post → ∀ z : ℕ → ℝ,
      monoL (pre ++ d :: post) ((a * (d + 1) + j) * sizeL post + r) z =
        monoL pre a z * z pre.length ^ j * monoL post r (fun t => z (t + pre.length + 1))
  | [], a, j, r, ha, hj, hr, z => by
    have : a = 0 := by simpa [sizeL] using ha
    subst this
    simp only [List.nil_append, Nat.zero_mul, Nat.zero_add, monoL, List.length_nil, one_mul,
      Nat.add_zero]
    exact monoL_cons_block d post j r hr z
  | e :: pre, a, j, r, ha, hj, hr, z => by
    have hP : 0 < sizeL pre := sizeL_pos pre
    have hS : 0 < sizeL post := sizeL_pos post
    have h1 : a % sizeL pre < sizeL pre := Nat.mod_lt _ hP
    have hinner : ((a % sizeL pre) * (d + 1) + j) * sizeL post + r <
        sizeL pre * ((d + 1) * sizeL post) := by
      have h2 : (a % sizeL pre) * (d + 1) + j + 1 ≤ sizeL pre * (d + 1) := by nlinarith
      calc ((a % sizeL pre) * (d + 1) + j) * sizeL post + r
          < ((a % sizeL pre) * (d + 1) + j) * sizeL post + sizeL post := by omega
        _ = ((a % sizeL pre) * (d + 1) + j + 1) * sizeL post := by ring
        _ ≤ sizeL pre * (d + 1) * sizeL post := Nat.mul_le_mul_right _ h2
        _ = _ := by ring
    have hK : (a * (d + 1) + j) * sizeL post + r = (a / sizeL pre) *
        (sizeL pre * ((d + 1) * sizeL post)) +
          (((a % sizeL pre) * (d + 1) + j) * sizeL post + r) := by
      conv_lhs => rw [← Nat.div_add_mod' a (sizeL pre)]
      ring
    have hR : sizeL (pre ++ d :: post) = sizeL pre * ((d + 1) * sizeL post) := by
      rw [sizeL_append, sizeL_cons]
    rw [List.cons_append, monoL, hR, hK, mul_add_div' _ _ _ hinner, mul_add_mod' _ _ _ hinner,
      monoL_split post d pre (a % sizeL pre) j r h1 hj hr]
    simp only [monoL, List.length_cons, mul_assoc]
    rfl

namespace Ball

theorem dec_getD_map (W : Array ℤ) (k : ℕ) :
    Word.dec ((W.map fun w => Word.enc w.toInt64).getD k Word.zero) = (W.getD k 0).toInt64 := by
  rw [Word.getD_map W (fun w => Word.enc w.toInt64) k 0 Word.zero Word.enc_toInt64_zero]
  exact Word.dec_enc _

theorem int_abs_le_norm (b : Ball) {c : ℕ → ℝ} (h : Encl b c) (k : ℕ) (hk : k < size b.degs) :
    |b.midZ k| ≤ b.norm := by
  have := abs_midZ_le_norm b h k hk
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem int_sum_le_norm (b : Ball) {c : ℕ → ℝ} (h : Encl b c) :
    ∑ k ∈ range (size b.degs), |b.midZ k| ≤ b.norm := by
  have := h.1
  have e : ∑ k ∈ range (size b.degs), |b.midZ k| =
      ((∑ k ∈ range (size b.degs), (b.midZ k).natAbs : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Int.natCast_natAbs]
  rw [e]; exact_mod_cast this

theorem real_sum_le_norm (b : Ball) {c : ℕ → ℝ} (h : Encl b c) :
    ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ)| ≤ b.norm := by
  have := int_sum_le_norm b h
  have e : ∑ k ∈ range (size b.degs), |(b.midZ k : ℝ)| =
      ((∑ k ∈ range (size b.degs), |b.midZ k| : ℤ) : ℝ) := by push_cast; rfl
  rw [e]; exact_mod_cast this

/-- The ghost coefficients are at most `norm + err` in the l1 norm (units `2 ^ exp`). -/
theorem sum_abs_ghost_le (b : Ball) {c : ℕ → ℝ} (h : Encl b c) :
    ∑ k ∈ range (size b.degs), |c k| ≤ (b.norm + b.err : ℝ) * 2 ^ b.exp := by
  have hp : (0 : ℝ) < 2 ^ b.exp := zpow_pos (by norm_num) _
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
        · exact real_sum_le_norm b h
        · exact h.2
    _ = _ := by ring

theorem normShift_lt (n : ℕ) (h : n < 2 ^ 62) : normShift n < 63 := by
  unfold normShift normBits
  split_ifs with h1
  · omega
  · have : Nat.log2 n < 62 := (Nat.log2_lt (by rintro rfl; exact h1 (Nat.two_pow_pos _))).mpr h
    omega

/-- The matrix kernel: with weights `W` within `werr` of `Wr * 2 ^ s` and column sums at most
`csum`, the result holds `f` with `z_i` replaced by `φ z` when `Σ_k z_i^k Wr k j = (φ z)^j`.

Proof steps:
* The weights
* The loop
* The scatter
* The error
* The value
* The final shift -/
theorem fibreMap_holds (b : Ball) (i d' : ℕ) (W : Array ℤ) (s csum werr : ℕ) (b' : Ball)
    (h : fibreMap b i d' W s csum werr = some b')
    (hcol : ∀ j ≤ deg b.degs i, ∑ k ∈ range (d' + 1),
      (W.getD (k * (deg b.degs i + 1) + j) 0).natAbs ≤ csum)
    (Wr : ℕ → ℕ → ℝ)
    (hWr : ∀ k ≤ d', ∀ j ≤ deg b.degs i,
      |Wr k j * 2 ^ s - (W.getD (k * (deg b.degs i + 1) + j) 0 : ℝ)| ≤ werr)
    (φ : (ℕ → ℝ) → ℝ)
    (hφ : ∀ z, ∀ j ≤ deg b.degs i, ∑ k ∈ range (d' + 1), z i ^ k * Wr k j = φ z ^ j)
    (f : (ℕ → ℝ) → ℝ) (hf : b.Holds f) :
    b'.Holds (fun z => f (Function.update z i (φ z))) ∧
      b'.degs = (pad b.degs (i + 1)).set! i d' := by
  obtain ⟨c, hc, hfc⟩ := hf
  unfold fibreMap at h
  simp only [deg_pad] at h
  set P := midPoly b
  set pre := preL P i
  set post := postL P i
  set d := deg b.degs i with hd
  set S := sizeL post
  set A := sizeL pre
  have hpl : pre.length = i := preL_length P i
  have hsplit : (pad b.degs (i + 1)).toList = pre ++ d :: post := pad_split P i
  set degs' := (pad b.degs (i + 1)).set! i d'
  have hset : degs'.toList = pre ++ d' :: post := by
    rw [toList_set!, hsplit, List.set_append, hpl]; simp
  set N := size (pad b.degs (i + 1))
  have hN : N = A * ((d + 1) * S) := by
    rw [show N = sizeL (pad b.degs (i + 1)).toList from rfl, hsplit, sizeL_append, sizeL_cons]
  have hNs : sizeL (pre ++ d :: post) = N := by rw [← hsplit]; rfl
  have hN0 : size b.degs = A * ((d + 1) * S) := by
    have : sizeL (pad b.degs (i + 1)).toList = sizeL b.degs.toList := by
      rw [pad_toList, sizeL_append, sizeL_replicate_zero, Nat.mul_one]
    rw [size, ← this, hsplit, sizeL_append, sizeL_cons]
  have hNb : N = size b.degs := hN.trans hN0.symm
  have hout : size degs' = A * ((d' + 1) * S) := by rw [size, hset, sizeL_append, sizeL_cons]
  have hout' : N / (d + 1) * (d' + 1) = size degs' := by
    rw [hN, hout, show A * ((d + 1) * S) = A * S * (d + 1) by ring,
      Nat.mul_div_cancel _ (Nat.succ_pos d)]
    ring
  have hS : 0 < S := sizeL_pos _
  rw [show inner (pad b.degs (i + 1)) i = S from rfl, hout'] at h
  by_cases hg : b.norm * csum < 2 ^ 62 ∧ csum < 2 ^ 62
  swap
  · rw [if_neg hg] at h; exact absurd h (by simp)
  rw [if_pos hg] at h
  try dsimp only at h
  set Ww := W.map fun w => Word.enc w.toInt64
  set acc := fibreLoop b Ww (d + 1) (d' + 1) S N 0 (Array.replicate (size degs') Word.zero)
  set t := normShift (l1w acc)
  set E := b.err * (csum + werr * (d' + 1)) + werr * (d' + 1) * b.norm
  set Wz : ℕ → ℕ → ℤ := fun u j => W.getD (u * (d + 1) + j) 0
  have hcolZ : ∀ j ≤ d, ∑ u ∈ range (d' + 1), |Wz u j| ≤ csum := fun j hj => by
    have := hcol j hj
    have e : ∑ u ∈ range (d' + 1), |Wz u j| =
        ((∑ u ∈ range (d' + 1), (W.getD (u * (d + 1) + j) 0).natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun u _ => (Int.natCast_natAbs _).symm
    rw [e]; exact_mod_cast this
  have hcolR : ∀ j ≤ d, ∑ u ∈ range (d' + 1), |(Wz u j : ℝ)| ≤ csum := fun j hj => by
    have := hcolZ j hj
    have e : ∑ u ∈ range (d' + 1), |(Wz u j : ℝ)| = ((∑ u ∈ range (d' + 1), |Wz u j| : ℤ) : ℝ) := by
      push_cast; rfl
    rw [e]; exact_mod_cast this
  have hWb : ∀ u ≤ d', ∀ j ≤ d, |Wz u j| ≤ csum := fun u hu j hj =>
    (Finset.single_le_sum (f := fun u => |Wz u j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))).trans (hcolZ j hj)
  have h62 : (b.norm * csum : ℤ) < 2 ^ 62 := by exact_mod_cast hg.1
  set V : ℕ → ℕ → ℤ := fun m u =>
    (Word.dec (Ww.getD (u * (d + 1) + m / S % (d + 1)) Word.zero) * b.get m).toInt
  obtain ⟨hsz, hrep⟩ := rep_fibreLoop b Ww (d + 1) (d' + 1) S V
    (fun m u hm => by simp [V, hm]) (fun _ _ _ => rfl) N 0 _ _ (rep_replicate (size degs'))
  rw [Array.size_replicate] at hsz
  have hj : ∀ w, w / S % (d + 1) ≤ d := fun w => Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos d))
  have hV : ∀ w < N, ∀ u ≤ d', V w u = Wz u (w / S % (d + 1)) * b.midZ w := by
    intro w hw u hu
    have hW1 := hWb u hu _ (hj w)
    have hm := int_abs_le_norm b hc w (hNb ▸ hw)
    have hW2 : (Wz u (w / S % (d + 1))).toInt64.toInt = Wz u (w / S % (d + 1)) := by
      rw [abs_le] at hW1
      exact Word.toInt_toInt64 _ (by omega) (by omega)
    have hdec : Word.dec (Ww.getD (u * (d + 1) + w / S % (d + 1)) Word.zero) =
        (Wz u (w / S % (d + 1))).toInt64 := dec_getD_map W _
    have hprod : |(Wz u (w / S % (d + 1))).toInt64.toInt * (b.get w).toInt| < 2 ^ 63 := by
      rw [hW2, abs_mul]
      calc |Wz u (w / S % (d + 1))| * |b.midZ w| ≤ csum * b.norm :=
            mul_le_mul hW1 hm (abs_nonneg _) (by positivity)
        _ < 2 ^ 63 := by linarith
    show (Word.dec (Ww.getD (u * (d + 1) + w / S % (d + 1)) Word.zero) * b.get w).toInt = _
    rw [hdec, Word.toInt_mul_of _ _ hprod, hW2]
    rfl
  set sc := range N ×ˢ range (d' + 1)
  set idx : ℕ × ℕ → ℕ := fun x => (x.1 / S / (d + 1) * (d' + 1) + x.2) * S + x.1 % S
  set g : ℕ × ℕ → ℝ := fun x => Wr x.2 (x.1 / S % (d + 1)) * c x.1
  have hsumV : ∑ x ∈ sc, |V x.1 x.2| ≤ csum * b.norm := by
    rw [Finset.sum_product]
    calc ∑ w ∈ range N, ∑ u ∈ range (d' + 1), |V w u|
        ≤ ∑ w ∈ range N, csum * |b.midZ w| := Finset.sum_le_sum fun w hw => by
          have hw' := Finset.mem_range.mp hw
          calc ∑ u ∈ range (d' + 1), |V w u|
              = (∑ u ∈ range (d' + 1), |Wz u (w / S % (d + 1))|) * |b.midZ w| := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun u hu => by
                  rw [hV w hw' u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)), abs_mul]
            _ ≤ csum * |b.midZ w| := mul_le_mul_of_nonneg_right (hcolZ _ (hj w)) (abs_nonneg _)
      _ ≤ csum * b.norm := by
          rw [← Finset.mul_sum, hNb]
          exact mul_le_mul_of_nonneg_left (int_sum_le_norm b hc) (by positivity)
  have hv63 : ∑ x ∈ sc, |V x.1 x.2| < 2 ^ 63 := by linarith
  have hidx : ∀ x ∈ sc, idx x < size degs' := by
    intro x hx
    obtain ⟨hw, hu⟩ := Finset.mem_product.mp hx
    rw [hout]
    have ha := decomp3_lt x.1 A (d + 1) S (by rw [← hN]; exact Finset.mem_range.mp hw)
    have hr : x.1 % S < S := Nat.mod_lt _ hS
    have hu' : x.2 < d' + 1 := Finset.mem_range.mp hu
    show (x.1 / S / (d + 1) * (d' + 1) + x.2) * S + x.1 % S < A * ((d' + 1) * S)
    have h1 : x.1 / S / (d + 1) * (d' + 1) + x.2 + 1 ≤ A * (d' + 1) := by nlinarith
    calc (x.1 / S / (d + 1) * (d' + 1) + x.2) * S + x.1 % S
        < (x.1 / S / (d + 1) * (d' + 1) + x.2) * S + S := by omega
      _ = (x.1 / S / (d + 1) * (d' + 1) + x.2 + 1) * S := by ring
      _ ≤ A * (d' + 1) * S := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hrep' : Rep acc fun T => ∑ x ∈ sc, if T = idx x then V x.1 x.2 else 0 :=
    hrep.congr fun T => by rw [Finset.sum_product]; simp [idx]
  have herr : ∑ x ∈ sc, |(V x.1 x.2 : ℝ) * 2 ^ (b.exp - s) - g x| ≤ E * 2 ^ (b.exp - s) := by
    set ρ : ℝ := 2 ^ (-(s : ℤ))
    have hρ : 0 < ρ := zpow_pos (by norm_num) _
    have hρs : ρ * 2 ^ s = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; simp
    have hq : (2 : ℝ) ^ (b.exp - s) = 2 ^ b.exp * ρ := by
      rw [← zpow_add₀ two_ne_zero]; ring_nf
    have hterm : ∀ w < N, ∀ u ≤ d', |(V w u : ℝ) * 2 ^ (b.exp - s) - g (w, u)| ≤
        ρ * (|(Wz u (w / S % (d + 1)) : ℝ)| * |(b.midZ w : ℝ) * 2 ^ b.exp - c w| +
          werr * |c w|) := by
      intro w hw u hu
      have hW := hWr u hu _ (hj w)
      set wr := Wr u (w / S % (d + 1))
      set wz : ℝ := (Wz u (w / S % (d + 1)) : ℝ)
      have hW' : |wr * 2 ^ s - wz| ≤ werr := hW
      rw [hV w hw u hu]
      push_cast
      have e1 : wz * (b.midZ w : ℝ) * 2 ^ (b.exp - s) - g (w, u) =
          wz * ρ * ((b.midZ w : ℝ) * 2 ^ b.exp - c w) + (wz * ρ - wr) * c w := by
        rw [hq]; simp only [g]; ring
      have e2 : |wz * ρ - wr| ≤ ρ * werr := by
        have : wz * ρ - wr = -(ρ * (wr * 2 ^ s - wz)) := by
          have h1 : ρ * (wr * 2 ^ s) = wr := by rw [mul_left_comm, hρs, mul_one]
          rw [mul_sub, h1]; ring
        rw [this, abs_neg, abs_mul, abs_of_pos hρ]
        exact mul_le_mul_of_nonneg_left hW' hρ.le
      rw [e1]
      calc _ ≤ |wz * ρ * ((b.midZ w : ℝ) * 2 ^ b.exp - c w)| + |(wz * ρ - wr) * c w| :=
            abs_add_le _ _
        _ = |wz| * ρ * |(b.midZ w : ℝ) * 2 ^ b.exp - c w| + |wz * ρ - wr| * |c w| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hρ]
        _ ≤ |wz| * ρ * |(b.midZ w : ℝ) * 2 ^ b.exp - c w| + ρ * werr * |c w| := by gcongr
        _ = _ := by ring
    rw [Finset.sum_product]
    calc ∑ w ∈ range N, ∑ u ∈ range (d' + 1), |(V w u : ℝ) * 2 ^ (b.exp - s) - g (w, u)|
        ≤ ∑ w ∈ range N, ρ * (csum * |(b.midZ w : ℝ) * 2 ^ b.exp - c w| +
            (d' + 1) * werr * |c w|) := Finset.sum_le_sum fun w hw => by
          have hw' := Finset.mem_range.mp hw
          calc ∑ u ∈ range (d' + 1), |(V w u : ℝ) * 2 ^ (b.exp - s) - g (w, u)|
              ≤ ∑ u ∈ range (d' + 1), ρ * (|(Wz u (w / S % (d + 1)) : ℝ)| *
                  |(b.midZ w : ℝ) * 2 ^ b.exp - c w| + werr * |c w|) :=
                Finset.sum_le_sum fun u hu =>
                  hterm w hw' u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
            _ = ρ * ((∑ u ∈ range (d' + 1), |(Wz u (w / S % (d + 1)) : ℝ)|) *
                  |(b.midZ w : ℝ) * 2 ^ b.exp - c w| + (d' + 1) * werr * |c w|) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                push_cast; ring
            _ ≤ _ := by
                gcongr
                exact hcolR _ (hj w)
      _ = ρ * (csum * ∑ w ∈ range N, |(b.midZ w : ℝ) * 2 ^ b.exp - c w| +
            (d' + 1) * werr * ∑ w ∈ range N, |c w|) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ρ * (csum * (b.err * 2 ^ b.exp) + (d' + 1) * werr * ((b.norm + b.err) * 2 ^ b.exp)) := by
          rw [hNb]
          gcongr
          · exact hc.2
          · exact sum_abs_ghost_le b hc
      _ = E * 2 ^ (b.exp - s) := by rw [hq]; simp only [E]; push_cast; ring
  obtain ⟨hhold, hl1⟩ := scatter_holds sc degs' (b.exp - s) acc E idx (fun x => V x.1 x.2) g
    (by rw [hsz]) hidx hrep' hv63 herr
  have hval : ∀ z, ∑ x ∈ sc, g x * monoL degs'.toList (idx x) z =
      f (Function.update z i (φ z)) := by
    intro z
    rw [hfc, ← evalL_append_zeros _ (i + 1 - b.degs.size), ← pad_toList, hsplit, evalL_flat,
      hset, Finset.sum_product, hNs]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' : w < N := Finset.mem_range.mp hw
    set a := w / S / (d + 1)
    set j := w / S % (d + 1)
    set r := w % S
    have ha : a < A := decomp3_lt w A (d + 1) S (by rw [← hN]; exact hw')
    have hr : r < S := Nat.mod_lt _ hS
    have hdec : (a * (d + 1) + j) * S + r = w := decomp3 w (d + 1) S
    have hmono : monoL (pre ++ d :: post) w (Function.update z i (φ z)) =
        monoL pre a z * φ z ^ j * monoL post r (fun t => z (t + pre.length + 1)) := by
      have := monoL_split post d pre a j r ha (hj w) hr (Function.update z i (φ z))
      rw [hdec] at this
      rw [this, monoL_congr pre a (z' := z) fun i' hi' => Function.update_of_ne (by omega) _ _,
        hpl, Function.update_self]
      congr 2
      funext t
      exact Function.update_of_ne (by omega) _ _
    calc ∑ u ∈ range (d' + 1), g (w, u) * monoL (pre ++ d' :: post) (idx (w, u)) z
        = ∑ u ∈ range (d' + 1), c w * monoL pre a z *
            monoL post r (fun t => z (t + pre.length + 1)) * (z i ^ u * Wr u j) :=
          Finset.sum_congr rfl fun u hu => by
            have hu' : u ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            show Wr u j * c w * monoL (pre ++ d' :: post) ((a * (d' + 1) + u) * S + r) z = _
            rw [monoL_split post d' pre a u r ha hu' hr z, hpl]; ring
      _ = c w * monoL pre a z * monoL post r (fun t => z (t + pre.length + 1)) * φ z ^ j := by
          rw [← Finset.mul_sum, hφ z j (hj w)]
      _ = c (0 + w) * monoL (pre ++ d :: post) w (Function.update z i (φ z)) := by
          rw [Nat.zero_add, hmono]; ring
  have ht : t < 63 := normShift_lt _ (by
    have : ((l1w acc : ℕ) : ℤ) < 2 ^ 62 := by linarith
    exact_mod_cast this)
  obtain rfl := Option.some.inj h
  refine ⟨?_, rfl⟩
  have hb' : coarsen (Ball.mk degs' (b.exp - s) acc (l1w acc) E) t = Ball.mk degs' (b.exp + t - s)
      (if t = 0 then acc else acc.map fun w => Word.enc (Word.dec w >>> t.toInt64))
      (l1w acc / 2 ^ t + if t = 0 then 0 else size degs')
      ((E + 2 ^ t - 1) / 2 ^ t + if t = 0 then 0 else size degs') := by
    unfold coarsen
    by_cases h0 : t = 0
    · simp only [h0, if_true, pow_zero, Nat.div_one, Nat.add_zero, Nat.add_sub_cancel,
        Nat.cast_zero, add_zero]
    · simp only [if_neg h0, if_pos ht]
      congr 1
      ring
  rw [← hb']
  exact coarsen_holds _ t _ (hhold.congr hval)

end Ball

end Nieuwland.HigherDimensions.Arith

/-! ## Substitutions: halving and the shift of one variable -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout Poly

namespace Ball

theorem getD_ofFn_lt {n : ℕ} (G : Fin n → ℤ) (m : ℕ) (hm : m < n) :
    (Array.ofFn G).getD m 0 = G ⟨m, hm⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hm),
    Array.getElem_ofFn]
  rfl

theorem idx_lt (d k j : ℕ) (hk : k ≤ d) (hj : j ≤ d) : k * (d + 1) + j < (d + 1) * (d + 1) := by
  nlinarith

theorem idx_div (d k j : ℕ) (hj : j ≤ d) : (k * (d + 1) + j) / (d + 1) = k :=
  mul_add_div' k (d + 1) j (by omega)

theorem idx_mod (d k j : ℕ) (hj : j ≤ d) : (k * (d + 1) + j) % (d + 1) = j :=
  mul_add_mod' k (d + 1) j (by omega)

/-- The entries of the halving matrix. -/
theorem halfMatrix_getD (d : ℕ) (up : Bool) (k j : ℕ) (hk : k ≤ d) (hj : j ≤ d) :
    (halfMatrix d up).getD (k * (d + 1) + j) 0 = if k ≤ j then
      (j.choose k : ℤ) * (if up then 1 else -1) ^ (j - k) * 2 ^ (d - j) else 0 := by
  unfold halfMatrix
  rw [getD_ofFn_lt _ _ (idx_lt d k j hk hj)]
  dsimp only
  rw [idx_div d k j hj, idx_mod d k j hj, binom_eq_choose]
  by_cases hkj : k ≤ j
  · rw [if_pos hkj, if_pos hkj]
    congr 2
    cases up
    · rcases Nat.even_or_odd (j - k) with he | ho
      · have : (j - k) % 2 = 0 := Nat.even_iff.mp he
        simp [this, he.neg_one_pow]
      · have : (j - k) % 2 = 1 := Nat.odd_iff.mp ho
        simp [this, ho.neg_one_pow]
    · simp
  · rw [if_neg hkj, if_neg hkj]

/-- `halfShift` holds `f` with `z_i` replaced by `(± 1 + z_i) / 2`.

Proof steps:
* The column sums are `2 ^ d`
* Exact weights
* The binomial theorem -/
theorem halfShift_holds (b : Ball) (i : ℕ) (up : Bool) (b' : Ball) (h : halfShift b i up = some b')
    (f : (ℕ → ℝ) → ℝ) (hf : b.Holds f) :
    b'.Holds (fun z => f (Function.update z i (((if up then 1 else -1) + z i) / 2))) ∧
      b'.degs = (pad b.degs (i + 1)).set! i (deg b.degs i) := by
  unfold halfShift at h
  set d := deg b.degs i
  set σ : ℝ := if up then 1 else -1 with hσdef
  have hσ : ((if up then 1 else -1 : ℤ) : ℝ) = σ := by
    rw [hσdef]; split_ifs <;> simp
  refine fibreMap_holds b i d (halfMatrix d up) d (2 ^ d) 0 b' h ?_
    (fun k j => ((halfMatrix d up).getD (k * (d + 1) + j) 0 : ℝ) / 2 ^ d) ?_
    (fun z => (σ + z i) / 2) ?_ f hf
  · intro j hj
    have hz : ∀ k ∈ Ico (j + 1) (d + 1),
        ((halfMatrix d up).getD (k * (d + 1) + j) 0).natAbs = 0 := fun k hk => by
      rw [Finset.mem_Ico] at hk
      rw [halfMatrix_getD d up k j (by omega) hj, if_neg (by omega), Int.natAbs_zero]
    have hnz : ∀ k ∈ range (j + 1), ((halfMatrix d up).getD (k * (d + 1) + j) 0).natAbs =
        j.choose k * 2 ^ (d - j) := fun k hk => by
      have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [halfMatrix_getD d up k j (by omega) hj, if_pos hk', Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_pow, Int.natAbs_pow]
      cases up <;> simp
    calc ∑ k ∈ range (d + 1), ((halfMatrix d up).getD (k * (d + 1) + j) 0).natAbs
        = ∑ k ∈ range (j + 1), j.choose k * 2 ^ (d - j) := by
          rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ d + 1 by omega),
            Finset.sum_eq_zero hz, add_zero]
          exact Finset.sum_congr rfl hnz
      _ = 2 ^ d := by
          rw [← Finset.sum_mul, Nat.sum_range_choose, ← pow_add, show j + (d - j) = d by omega]
      _ ≤ 2 ^ d := le_rfl
  · intro k _ j _
    show |((halfMatrix d up).getD (k * (d + 1) + j) 0 : ℝ) / 2 ^ d * 2 ^ d -
      ((halfMatrix d up).getD (k * (d + 1) + j) 0 : ℝ)| ≤ ((0 : ℕ) : ℝ)
    rw [div_mul_cancel₀ _ (by positivity), sub_self, abs_zero, Nat.cast_zero]
  · intro z j hj
    show ∑ k ∈ range (d + 1), z i ^ k * (((halfMatrix d up).getD (k * (d + 1) + j) 0 : ℝ) / 2 ^ d)
      = ((σ + z i) / 2) ^ j
    have e : (2 : ℝ) ^ d = 2 ^ (d - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
    have hW : ∀ k ≤ d, (((halfMatrix d up).getD (k * (d + 1) + j) 0 : ℤ) : ℝ) / 2 ^ d =
        if k ≤ j then (j.choose k : ℝ) * σ ^ (j - k) / 2 ^ j else 0 := fun k hk => by
      rw [halfMatrix_getD d up k j hk hj]
      by_cases hkj : k ≤ j
      · rw [if_pos hkj, if_pos hkj, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, hσ,
          Int.cast_natCast, Int.cast_ofNat, e, ← div_div,
          mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ (d - j) ≠ 0)]
      · rw [if_neg hkj, if_neg hkj, Int.cast_zero, zero_div]
    calc ∑ k ∈ range (d + 1), z i ^ k * (((halfMatrix d up).getD (k * (d + 1) + j) 0 : ℝ) / 2 ^ d)
        = ∑ k ∈ range (d + 1),
            (if k ≤ j then z i ^ k * σ ^ (j - k) * (j.choose k : ℝ) / 2 ^ j else 0) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hW k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
            split_ifs <;> ring
      _ = ∑ k ∈ range (j + 1),
            (if k ≤ j then z i ^ k * σ ^ (j - k) * (j.choose k : ℝ) / 2 ^ j else 0) :=
          (Finset.sum_subset (fun x hx => by simp at hx ⊢; omega) fun k _ hk => by
            simp at hk; simp [show ¬ k ≤ j by omega]).symm
      _ = ((σ + z i) / 2) ^ j := by
          rw [div_pow, add_comm σ, add_pow, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_pos (by simp at hk; omega), div_eq_mul_inv]

/-- The real error of `shiftInt`: at most one unit. -/
theorem abs_shiftInt_sub_le (X u : ℤ) : |(X : ℝ) * 2 ^ (-u) - (shiftInt X u : ℝ)| ≤ 1 := by
  by_cases hu : 0 ≤ u
  · have hs : shiftInt X u = X >>> u.toNat := by unfold shiftInt; rw [if_pos hu]
    have h := abs_shiftRight_sub_le X u.toNat 0
    rw [Int.toNat_of_nonneg hu, zpow_zero, mul_one, zero_sub] at h
    rw [hs, abs_sub_comm]
    exact h
  · rw [shiftInt_of_nonpos X u (by omega)]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -u), sub_self, abs_zero]
    exact zero_le_one

theorem pow_val (x : Dy) (n : ℕ) : x.val ^ n = (x.man : ℝ) ^ n * 2 ^ (x.exp * (n : ℤ)) := by
  rw [Dy.val, mul_pow, ← zpow_natCast ((2 : ℝ) ^ x.exp) n, ← zpow_mul]

/-- The entries of the rounded Taylor matrix are within one unit of the exact weights. -/
theorem taylorRound_getD (c h : Dy) (d s k j : ℕ) (hk : k ≤ d) (hj : j ≤ d) :
    |(if k ≤ j then (j.choose k : ℝ) * c.val ^ (j - k) * h.val ^ k else 0) * 2 ^ s -
      ((taylorRound c h d s).getD (k * (d + 1) + j) 0 : ℝ)| ≤ 1 := by
  unfold taylorRound
  rw [getD_ofFn_lt _ _ (idx_lt d k j hk hj)]
  dsimp only
  rw [idx_div d k j hj, idx_mod d k j hj, binom_eq_choose]
  by_cases hkj : k ≤ j
  · rw [if_pos hkj, if_pos hkj]
    have hval : (j.choose k : ℝ) * c.val ^ (j - k) * h.val ^ k * 2 ^ s =
        (((j.choose k : ℤ) * c.man ^ (j - k) * h.man ^ k : ℤ) : ℝ) *
          2 ^ (-(-(c.exp * ((j - k : ℕ) : ℤ) + h.exp * (k : ℤ) + (s : ℤ)))) := by
      rw [neg_neg, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, pow_val, pow_val, zpow_natCast]
      push_cast
      ring
    rw [hval]
    exact abs_shiftInt_sub_le _ _
  · rw [if_neg hkj, if_neg hkj]
    simp

theorem fold_add_sum_nat' (n : ℕ) (g : ℕ → ℕ) :
    Nat.fold n (fun j _ acc => acc + g j) 0 = ∑ j ∈ range n, g j :=
  fold_invariant (fun m (acc : ℕ) => acc = ∑ j ∈ range m, g j) n _ 0 (by simp)
    fun i _ acc h => by rw [h, Finset.sum_range_succ]

/-- The column sums of a flattened square matrix are at most `colSum`. -/
theorem le_colSum (W : Array ℤ) (d j : ℕ) (hj : j ≤ d) :
    ∑ k ∈ range (d + 1), (W.getD (k * (d + 1) + j) 0).natAbs ≤ colSum W d := by
  unfold colSum
  refine fold_invariant (fun m (acc : ℕ) => ∀ j' < m, ∑ k ∈ range (d + 1),
      (W.getD (k * (d + 1) + j') 0).natAbs ≤ acc) (d + 1)
    (fun j _ m => max m
      (Nat.fold (d + 1) (fun k _ acc => acc + (W.getD (k * (d + 1) + j) 0).natAbs) 0)) 0
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun m _ acc h j' hj' => ?_) j (by omega)
  rw [fold_add_sum_nat' (d + 1) fun k => (W.getD (k * (d + 1) + m) 0).natAbs]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
  · exact (h j' hlt).trans (le_max_left _ _)
  · exact le_max_right _ _

/-- `shiftVar` holds `f` with `z_i` replaced by `c + h z_i`. -/
theorem shiftVar_holds (b : Ball) (i : ℕ) (c h : Dy) (b' : Ball) (hs : shiftVar b i c h = some b')
    (f : (ℕ → ℝ) → ℝ) (hf : b.Holds f) :
    b'.Holds (fun z => f (Function.update z i (c.val + h.val * z i))) ∧
      b'.degs = (pad b.degs (i + 1)).set! i (deg b.degs i) := by
  unfold shiftVar at hs
  simp only [Option.bind_eq_bind] at hs
  rcases hr : reduce b (shiftBits (size b.degs) (deg b.degs i)) with _ | b1
  · simp [hr] at hs
  simp only [hr, Option.bind_some] at hs
  obtain ⟨hb1, -, hd1⟩ := reduce_holds b _ b1 hr f hf
  rw [← hd1] at hs ⊢
  refine fibreMap_holds b1 i (deg b1.degs i) _ _ _ 1 b' hs
    (fun j hj => le_colSum _ _ j hj)
    (fun k j => if k ≤ j then (j.choose k : ℝ) * c.val ^ (j - k) * h.val ^ k else 0)
    (fun k hk j hj => (taylorRound_getD c h _ _ k j hk hj).trans (by norm_num))
    (fun z => c.val + h.val * z i) (fun z j hj => ?_) f hb1
  set d := deg b1.degs i
  calc ∑ k ∈ range (d + 1), z i ^ k *
        (if k ≤ j then (j.choose k : ℝ) * c.val ^ (j - k) * h.val ^ k else 0)
      = ∑ k ∈ range (j + 1), z i ^ k *
          (if k ≤ j then (j.choose k : ℝ) * c.val ^ (j - k) * h.val ^ k else 0) :=
        (Finset.sum_subset (fun x hx => by simp at hx ⊢; omega) fun k _ hk => by
          simp at hk; simp [show ¬ k ≤ j by omega]).symm
    _ = (c.val + h.val * z i) ^ j := by
        rw [add_comm c.val, add_pow]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (by simp at hk; omega)]; ring

end Ball

end Nieuwland.HigherDimensions.Arith
