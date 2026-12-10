import HigherDimensions.Modules.Arith.PolyLemmas
import Mathlib.Tactic.GCongr

/-!
# Bounds of exact polynomials

* on the cube `[-1, 1]^n` (Rust's `bound_on_cube`): `eval_le_upper`, `lower_le_eval`,
  `eval_le_upperRows` (many linear combinations of the same polynomials), `eval_of_isZero`,
  `eval_of_size_eq_one`;
* on a box with radius variables in `[lo, hi]` (`0 ≤ lo`) and the others in `[-1, 1]` (the checker's
  crude bound): `eval_le_crudeUpper`.
-/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

namespace Poly

/-! ### Bounds on the cube -/

/-- Rust's bound of one term: `|c|` if the monomial has an odd exponent, else `max c 0`. -/
noncomputable def termBound (c : ℝ) (odd : Bool) : ℝ := if odd then |c| else max c 0

theorem boundSum_flat (p : Poly) (ds : List ℕ) (off : ℕ) (odd : Bool) :
    (boundSum p ds off odd : ℝ) =
      ∑ k ∈ range (sizeL ds), termBound (p.get (off + k)) (odd || oddL ds k) := by
  induction ds generalizing off odd with
  | nil =>
    simp only [boundSum, sizeL_nil, Finset.range_one, Finset.sum_singleton, Nat.add_zero, oddL,
      Bool.or_false, termBound]
    split_ifs <;> push_cast [Int.natCast_natAbs] <;> rfl
  | cons d ds ih =>
    have hS := sizeL_pos ds
    simp only [boundSum]
    rw [fold_add_sum]
    push_cast
    simp only [ih, sizeL_cons, sum_range_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have h1 : (j * sizeL ds + r) / sizeL ds = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hr']; simp
    have h2 : (j * sizeL ds + r) % sizeL ds = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
    simp only [oddL, h1, h2, Bool.or_assoc, Nat.add_assoc]

theorem mul_le_termBound (c m : ℝ) (odd : Bool) (hm : |m| ≤ 1) (hodd : odd = false → 0 ≤ m) :
    c * m ≤ termBound c odd := by
  unfold termBound
  cases odd
  · have h0 := hodd rfl
    have h1 : m ≤ 1 := (abs_le.mp hm).2
    simp only [Bool.false_eq_true, if_false]
    rcases le_or_gt 0 c with hc | hc
    · rw [max_eq_left hc]; nlinarith
    · rw [max_eq_right hc.le]; nlinarith
  · simp only [if_true]
    calc c * m ≤ |c * m| := le_abs_self _
      _ = |c| * |m| := abs_mul _ _
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = |c| := mul_one _

theorem InCube.mono {n m : ℕ} {z : ℕ → ℝ} (h : InCube n z) (hm : m ≤ n) : InCube m z :=
  fun i hi => h i (by omega)

/-- Rust's cube bound is an upper bound. -/
theorem eval_le_upper (p : Poly) (z : ℕ → ℝ) (hz : InCube p.degs.size z) :
    p.eval z ≤ p.upper.val := by
  rw [eval_eq, upper, Dy.val, mul_comm _ ((2 : ℝ) ^ p.exp)]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_pos (by norm_num) _).le
  push_cast
  rw [boundSum_flat, evalA, evalL_flat]
  have hS := sizeL_pos p.degs.toList
  obtain ⟨n, hn⟩ : ∃ n, sizeL p.degs.toList = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hS).symm⟩
  rw [hn, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_add, monoL_zero, oddL_zero, Bool.false_or, mul_one]
  have hz' : InCube p.degs.toList.length z := by simpa using hz
  have hsum : ∑ k ∈ range n, (p.coef.getD (k + 1) 0 : ℝ) * monoL p.degs.toList (k + 1) z ≤
      ∑ k ∈ range n, termBound (p.get (k + 1)) (oddL p.degs.toList (k + 1)) :=
    Finset.sum_le_sum fun k _ => mul_le_termBound _ _ _ (abs_monoL_le_one _ _ _ hz')
      fun h => monoL_nonneg _ _ _ h
  have h0 : termBound (p.get 0) false + min (p.get 0 : ℝ) 0 = (p.coef.getD 0 0 : ℝ) := by
    simp only [termBound, Bool.false_eq_true, if_false]
    rw [max_add_min, add_zero]; rfl
  have : ((min (p.get 0) 0 : Int) : ℝ) = min (p.get 0 : ℝ) 0 := by push_cast; rfl
  linarith

theorem degs_neg (p : Poly) : p.neg.degs = p.degs := rfl

/-- The lower bound (`-upper (-p)`). -/
theorem lower_le_eval (p : Poly) (z : ℕ → ℝ) (hz : InCube p.degs.size z) :
    p.lower.val ≤ p.eval z := by
  have := eval_le_upper p.neg z hz
  rw [eval_neg] at this
  rw [lower, Dy.val_neg]
  linarith

theorem eval_of_isZero (p : Poly) (h : isZero p = true) (z : ℕ → ℝ) : p.eval z = 0 := by
  simp only [isZero, nat_all_iff, beq_iff_eq] at h
  rw [eval_eq, evalA, evalL_flat, Finset.sum_eq_zero fun k hk => by
    rw [Nat.zero_add, show p.coef.getD k 0 = p.get k from rfl, h k (Finset.mem_range.mp hk)]; simp,
    mul_zero]

/-! ### Sizes of layouts -/

theorem degs_size_add (p q : Poly) : (add p q).degs.size = max p.degs.size q.degs.size := by
  unfold add
  split_ifs with h
  · have : p.degs = q.degs := by simpa using h
    simp [addSame, this]
  · simp only [addSame]
    rw [widen_degs _ _ (by simp [join])]
    simp [join]

theorem degs_size_scale (c : Dy) (p : Poly) : (scale c p).degs.size = p.degs.size := rfl

theorem degs_size_axpy (p : Poly) (c : Dy) (q : Poly) :
    (axpy p c q).degs.size = max p.degs.size q.degs.size := by
  simp [axpy, degs_size_add, degs_size_scale]

/-- One row of `upperRows` before its bound. -/
def rowPoly (slots : Array Poly) (row : Array Dy) : Poly :=
  Nat.fold row.size (fun i h acc => axpy acc row[i] (slots.getD (i + 1) (const 0)))
    (slots.getD 0 (const 0))

/-- The value of one row of `upperRows`. -/
theorem rowPoly_spec (slots : Array Poly) (row : Array Dy) (n : ℕ)
    (hs : ∀ j, (slots.getD j (const 0)).degs.size ≤ n) :
    (rowPoly slots row).degs.size ≤ n ∧ ∀ z, (rowPoly slots row).eval z =
      (slots.getD 0 (const 0)).eval z + ∑ i ∈ range row.size, (row.getD i ⟨0, 0⟩).val *
        (slots.getD (i + 1) (const 0)).eval z := by
  refine fold_invariant (fun m (P : Poly) => P.degs.size ≤ n ∧ ∀ z, P.eval z =
      (slots.getD 0 (const 0)).eval z + ∑ i ∈ range m, (row.getD i ⟨0, 0⟩).val *
        (slots.getD (i + 1) (const 0)).eval z) row.size _ _ ⟨hs 0, fun z => by simp⟩
    fun i hi P ⟨h1, h2⟩ => ⟨?_, fun z => ?_⟩
  · rw [degs_size_axpy]; exact max_le h1 (hs _)
  · rw [eval_axpy, h2, Finset.sum_range_succ, add_assoc]
    simp [Array.getD_eq_getD_getElem?, hi]

/-- Every row's bound: `slots[0] + Σ_i row[i] * slots[i+1] ≤ upperRows[m]` on the cube. -/
theorem eval_le_upperRows (slots : Array Poly) (rows : Array (Array Dy)) (m : ℕ)
    (hm : m < rows.size) (n : ℕ) (hs : ∀ j, (slots.getD j (const 0)).degs.size ≤ n)
    (z : ℕ → ℝ) (hz : InCube n z) :
    (slots.getD 0 (const 0)).eval z + ∑ i ∈ range rows[m].size,
        (rows[m].getD i ⟨0, 0⟩).val * (slots.getD (i + 1) (const 0)).eval z ≤
      ((upperRows slots rows)[m]'(by simpa [upperRows] using hm)).val := by
  obtain ⟨h1, h2⟩ := rowPoly_spec slots rows[m] n hs
  rw [← h2 z]
  have e : (upperRows slots rows)[m]'(by simpa [upperRows] using hm) =
      upper (rowPoly slots rows[m]) := by simp [upperRows, rowPoly]
  rw [e]
  exact eval_le_upper _ z (InCube.mono hz h1)

end Poly

end Nieuwland.HigherDimensions.Arith

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

@[simp] theorem Dy.val_zero' : (0 : Dy).val = 0 := by
  show ((0 : ℤ) : ℝ) * (2 : ℝ) ^ (0 : ℤ) = 0; simp

@[simp] theorem Dy.val_one' : (1 : Dy).val = 1 := by
  show ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (0 : ℤ) = 1; simp

theorem fold_add_sum_dy (n : ℕ) (g : ℕ → Dy) :
    (Nat.fold n (fun j _ acc => acc + g j) (0 : Dy)).val = ∑ j ∈ range n, (g j).val := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, Dy.val_add', ih, Finset.sum_range_succ]

namespace Poly

theorem powAt_eq (t : Array Dy) (x : Dy) (j : ℕ) (ht : ∀ (h : j < t.size), t[j] = x.pow j) :
    powAt t x j = x.pow j := by
  unfold powAt
  split_ifs with h
  · exact ht h
  · rfl

theorem powAt_table (d : ℕ) (n : ℕ) (x : ℕ → Dy) (e : ℕ → ℕ) (i j : ℕ) :
    powAt ((Array.ofFn (n := n) fun i => powTable (x i) (e i)).getD i #[]) (x i) j =
      (x i).pow j := by
  refine powAt_eq _ _ _ fun h => ?_
  by_cases hi : i < n
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, dite_true,
      Option.getD_some, powTable, Array.getElem_ofFn]
  · simp [Array.getD_eq_getD_getElem?, hi] at h

/-- One term of the crude bound. -/
theorem le_crudeTerm (c : Int) (zlo zhi : Dy) (odd even : Bool) (r u : ℝ)
    (h0 : 0 ≤ zlo.val) (h1 : zlo.val ≤ r) (h2 : r ≤ zhi.val) (hu : |u| ≤ 1)
    (hodd : odd = false → 0 ≤ u) (heven : odd = false → even = false → u = 1) :
    r * u * c ≤ (crudeTerm c zlo zhi odd even).val := by
  have hr : 0 ≤ r := h0.trans h1
  have hu1 : u ≤ 1 := (abs_le.mp hu).2
  unfold crudeTerm
  split_ifs with hc ho hn he
  · simp [hc]
  · have hc' : (((c.natAbs : Int)) : ℝ) = |(c : ℝ)| := by rw [Int.natCast_natAbs, Int.cast_abs]
    have hz : 0 ≤ zhi.val := h0.trans (h1.trans h2)
    rw [Dy.val_mul, Dy.val_mk, hc', zpow_zero, mul_one]
    calc r * u * c ≤ |r * u * c| := le_abs_self _
      _ = r * |u| * |(c : ℝ)| := by rw [abs_mul, abs_mul, abs_of_nonneg hr]
      _ ≤ zhi.val * 1 * |(c : ℝ)| := by gcongr
      _ = |(c : ℝ)| * zhi.val := by ring
  · have hu0 := hodd (by simpa using ho)
    have hc' : (c : ℝ) < 0 := by exact_mod_cast hn
    have : 0 ≤ r * u := mul_nonneg hr hu0
    rw [Dy.val_zero']
    nlinarith
  · have hu' := heven (by simpa using ho) (by simpa using he)
    have hc' : (c : ℝ) < 0 := by exact_mod_cast hn
    rw [Dy.val_mul, Dy.val_mk, zpow_zero, mul_one, hu', mul_one]
    nlinarith
  · have hu0 := hodd (by simpa using ho)
    have hc' : (0 : ℝ) ≤ c := by exact_mod_cast (not_lt.mp hn)
    rw [Dy.val_mul, Dy.val_mk, zpow_zero, mul_one]
    have : r * u ≤ zhi.val := by nlinarith
    nlinarith

/-- The recursion of the crude bound bounds the polynomial on the box. -/
theorem le_crudeSum (p : Poly) (rad : Array Bool) (lo hi : Array Dy)
    (plo phi : Array (Array Dy))
    (hplo : ∀ i j, powAt (plo.getD i #[]) (lo.getD i 0) j = (lo.getD i 0).pow j)
    (hphi : ∀ i j, powAt (phi.getD i #[]) (hi.getD i 0) j = (hi.getD i 0).pow j)
    (N : ℕ) (y : ℕ → ℝ)
    (hrad : ∀ i < N, rad.getD i false = true →
      0 ≤ (lo.getD i 0).val ∧ (lo.getD i 0).val ≤ y i ∧ y i ≤ (hi.getD i 0).val)
    (hcube : ∀ i < N, rad.getD i false = false → |y i| ≤ 1) :
    ∀ (ds : List ℕ) (i off : ℕ) (zlo zhi : Dy) (odd even : Bool) (r u : ℝ),
      i + ds.length ≤ N → 0 ≤ zlo.val → zlo.val ≤ r → r ≤ zhi.val → |u| ≤ 1 →
      (odd = false → 0 ≤ u) → (odd = false → even = false → u = 1) →
      r * u * evalL ds p.coefR off (fun t => y (t + i)) ≤
        (crudeSum p rad lo hi plo phi i ds off zlo zhi odd even).val
  | [], i, off, zlo, zhi, odd, even, r, u, _, h0, h1, h2, hu, ho, he => by
      simp only [evalL, crudeSum, coefR]
      exact le_crudeTerm _ _ _ _ _ r u h0 h1 h2 hu ho he
  | d :: ds, i, off, zlo, zhi, odd, even, r, u, hN, h0, h1, h2, hu, ho, he => by
      simp only [evalL, crudeSum]
      rw [fold_add_sum_dy, Finset.mul_sum]
      have hN' : i + 1 + ds.length ≤ N := by simp at hN; omega
      have hiN : i < N := by omega
      have hz : (fun t => y (t + 1 + i)) = fun t => y (t + (i + 1)) :=
        funext fun t => by rw [Nat.add_assoc, Nat.add_comm 1 i]
      have hr : 0 ≤ r := h0.trans h1
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Nat.zero_add, hz]
      by_cases hri : rad.getD i false = true
      · rw [if_pos hri]
        obtain ⟨hl0, hly, hyh⟩ := hrad i hiN hri
        have hpl : (lo.getD i 0).val ^ j ≤ y i ^ j := pow_le_pow_left₀ hl0 hly j
        have hph : y i ^ j ≤ (hi.getD i 0).val ^ j := pow_le_pow_left₀ (hl0.trans hly) hyh j
        have hy0 : 0 ≤ y i ^ j := pow_nonneg (hl0.trans hly) j
        have := le_crudeSum p rad lo hi plo phi hplo hphi N y hrad hcube ds (i + 1)
          (off + j * sizeL ds) (zlo * powAt (plo.getD i #[]) (lo.getD i 0) j)
          (zhi * powAt (phi.getD i #[]) (hi.getD i 0) j) odd even (r * y i ^ j) u hN'
          (by rw [Dy.val_mul', hplo, Dy.val_pow]; exact mul_nonneg h0 (pow_nonneg hl0 j))
          (by rw [Dy.val_mul', hplo, Dy.val_pow]; exact mul_le_mul h1 hpl (pow_nonneg hl0 j) hr)
          (by rw [Dy.val_mul', hphi, Dy.val_pow]
              exact mul_le_mul h2 hph hy0 (h0.trans (h1.trans h2)))
          hu ho he
        calc r * u * (y i ^ j * evalL ds p.coefR (off + j * sizeL ds) fun t => y (t + (i + 1)))
            = r * y i ^ j * u * evalL ds p.coefR (off + j * sizeL ds)
                (fun t => y (t + (i + 1))) := by ring
          _ ≤ _ := this
      · rw [if_neg hri]
        have hyi := hcube i hiN (by simpa using hri)
        have hyj : |y i ^ j| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hyi
        have := le_crudeSum p rad lo hi plo phi hplo hphi N y hrad hcube ds (i + 1)
          (off + j * sizeL ds) zlo zhi (odd || j % 2 == 1) (even || 0 < j) r (u * y i ^ j) hN'
          h0 h1 h2
          (by rw [abs_mul]; exact mul_le_one₀ hu (abs_nonneg _) hyj)
          (fun h => by
            have h1 : odd = false := by cases odd <;> simp_all
            have h2 : j % 2 ≠ 1 := by intro hj; simp [hj] at h
            have hev : Even j := Nat.even_iff.mpr (by omega)
            exact mul_nonneg (ho h1) (hev.pow_nonneg _))
          (fun h h' => by
            have h1 : odd = false := by cases odd <;> simp_all
            have h1' : even = false := by cases even <;> simp_all
            have hj : j = 0 := by
              by_contra hj; have : 0 < j := Nat.pos_of_ne_zero hj; simp [this] at h'
            rw [hj, pow_zero, mul_one]; exact he h1 h1')
        calc r * u * (y i ^ j * evalL ds p.coefR (off + j * sizeL ds) fun t => y (t + (i + 1)))
            = r * (u * y i ^ j) * evalL ds p.coefR (off + j * sizeL ds)
                (fun t => y (t + (i + 1))) := by ring
          _ ≤ _ := this

/-- The crude bound term by term: an upper bound of `p` where the radius variables (`rad`) lie in
`[lo, hi]` (`0 ≤ lo`) and the others in `[-1, 1]` (only the variables of the layout matter). -/
theorem eval_le_crudeRef (p : Poly) (rad : Array Bool) (lo hi : Array Dy) (y : ℕ → ℝ)
    (hrad : ∀ i < p.degs.size, rad.getD i false = true →
      0 ≤ (lo.getD i 0).val ∧ (lo.getD i 0).val ≤ y i ∧ y i ≤ (hi.getD i 0).val)
    (hcube : ∀ i < p.degs.size, rad.getD i false = false → |y i| ≤ 1) :
    p.eval y ≤ (crudeRef p rad lo hi).val := by
  have h := le_crudeSum p rad lo hi _ _
    (fun i j => powAt_table 0 p.degs.size (fun i => lo.getD i 0) (fun i => deg p.degs i) i j)
    (fun i j => powAt_table 0 p.degs.size (fun i => hi.getD i 0) (fun i => deg p.degs i) i j)
    p.degs.size y hrad hcube p.degs.toList 0 0 1 1 false false 1 1 (by simp)
    (by simp) (by simp) (by simp) (by simp) (fun _ => zero_le_one)
    (fun _ _ => rfl)
  rw [one_mul, one_mul] at h
  rw [crudeRef, Dy.val_mulPow2, eval_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right h (zpow_pos (by norm_num) _).le

/-! ### The crude bound by radius monomials -/

theorem length_radL (rad : Array Bool) : ∀ (i : ℕ) (ds : List ℕ), (radL rad i ds).length = ds.length
  | _, [] => rfl
  | i, _ :: ds => by simp [radL, length_radL rad (i + 1) ds]

/-- The value of an accumulator of `crudeAcc`: its first `sizeL rl` entries times the monomials of
the radius layout `rl` at `H`, the next ones at `L`. -/
noncomputable def accVal (rl : List ℕ) (H L : ℕ → ℝ) (acc : Array Int) : ℝ :=
  ∑ r ∈ range (sizeL rl),
    ((acc.getD r 0 : ℝ) * monoL rl r H + (acc.getD (sizeL rl + r) 0 : ℝ) * monoL rl r L)

theorem accVal_modify_hi (rl : List ℕ) (H L : ℕ → ℝ) (acc : Array Int) (m : ℕ) (v : Int)
    (hs : acc.size = 2 * sizeL rl) (hm : m < sizeL rl) :
    accVal rl H L (acc.modify m (· + v)) = accVal rl H L acc + v * monoL rl m H := by
  unfold accVal
  simp only [getD_modify_add, Int.cast_add]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single m]
  · have : ¬ (sizeL rl + m = m ∧ m < acc.size) := fun h => by omega
    simp only [true_and, if_pos (show m < acc.size by omega), if_neg this]
    push_cast; ring
  · intro r _ hr
    have h1 : ¬ (r = m ∧ m < acc.size) := fun h => hr h.1
    have h2 : ¬ (sizeL rl + r = m ∧ m < acc.size) := fun h => by omega
    simp only [if_neg h1, if_neg h2]; push_cast; ring
  · intro h; exact absurd (mem_range.mpr hm) h

theorem accVal_modify_lo (rl : List ℕ) (H L : ℕ → ℝ) (acc : Array Int) (m : ℕ) (v : Int)
    (hs : acc.size = 2 * sizeL rl) (hm : m < sizeL rl) :
    accVal rl H L (acc.modify (sizeL rl + m) (· + v)) = accVal rl H L acc + v * monoL rl m L := by
  unfold accVal
  simp only [getD_modify_add, Int.cast_add]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single m]
  · have : ¬ (m = sizeL rl + m ∧ sizeL rl + m < acc.size) := fun h => by
      have := sizeL_pos rl; omega
    simp only [true_and, if_pos (show sizeL rl + m < acc.size by omega), if_neg this]
    push_cast; ring
  · intro r _ hr
    have h1 : ¬ (r = sizeL rl + m ∧ sizeL rl + m < acc.size) := fun h => by
      have := mem_range.mp ‹r ∈ range (sizeL rl)›; omega
    have h2 : ¬ (sizeL rl + r = sizeL rl + m ∧ sizeL rl + m < acc.size) := fun h => hr (by omega)
    simp only [if_neg h1, if_neg h2]; push_cast; ring
  · intro h; exact absurd (mem_range.mpr hm) h

theorem size_modify' (acc : Array Int) (m : ℕ) (f : Int → Int) :
    (acc.modify m f).size = acc.size := Array.size_modify ..

/-- `monoL` of an index `j * S + r` of a layout `d :: ds` (`S = sizeL ds`, `r < S`). -/
theorem monoL_cons_block (d : ℕ) (ds : List ℕ) (j r : ℕ) (hr : r < sizeL ds) (z : ℕ → ℝ) :
    monoL (d :: ds) (j * sizeL ds + r) z = z 0 ^ j * monoL ds r (fun t => z (t + 1)) := by
  have hS := sizeL_pos ds
  have h1 : (j * sizeL ds + r) / sizeL ds = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hr]; simp
  have h2 : (j * sizeL ds + r) % sizeL ds = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  simp only [monoL, h1, h2]

/-- `crudeAcc` adds the value of `crudeSum` to `accVal`, when `zlo`, `zhi` are the radius factors
of the prefix (the offset `roff` and the monomials of the radius layout from `i` on). -/
theorem crudeAcc_spec (p : Poly) (rad : Array Bool) (lo hi : Array Dy)
    (plo phi : Array (Array Dy))
    (hplo : ∀ i j, powAt (plo.getD i #[]) (lo.getD i 0) j = (lo.getD i 0).pow j)
    (hphi : ∀ i j, powAt (phi.getD i #[]) (hi.getD i 0) j = (hi.getD i 0).pow j)
    (rl : List ℕ) (H L : ℕ → ℝ)
    (hH : ∀ i, rad.getD i false = true → H i = (hi.getD i 0).val)
    (hL : ∀ i, rad.getD i false = true → L i = (lo.getD i 0).val) :
    ∀ (ds : List ℕ) (i off roff : ℕ) (zlo zhi : Dy) (odd even : Bool) (acc : Array Int),
      acc.size = 2 * sizeL rl → roff + sizeL (radL rad i ds) ≤ sizeL rl →
      (∀ r < sizeL (radL rad i ds),
        zhi.val * monoL (radL rad i ds) r (fun t => H (t + i)) = monoL rl (roff + r) H) →
      (∀ r < sizeL (radL rad i ds),
        zlo.val * monoL (radL rad i ds) r (fun t => L (t + i)) = monoL rl (roff + r) L) →
      (crudeAcc p rad (sizeL rl) i ds (radL rad i ds) off roff odd even acc).size =
        2 * sizeL rl ∧
      accVal rl H L (crudeAcc p rad (sizeL rl) i ds (radL rad i ds) off roff odd even acc) =
        accVal rl H L acc + (crudeSum p rad lo hi plo phi i ds off zlo zhi odd even).val
  | [], i, off, roff, zlo, zhi, odd, even, acc, hs, hr, hzh, hzl => by
    have hr' : roff < sizeL rl := by simpa [radL] using hr
    have hh := hzh 0 (by simp [radL])
    have hl := hzl 0 (by simp [radL])
    simp only [radL, monoL, mul_one, Nat.add_zero] at hh hl
    simp only [crudeAcc, crudeSum, crudeTerm]
    split_ifs with h0 ho hn he
    · exact ⟨hs, by simp⟩
    · refine ⟨by rw [size_modify', hs], ?_⟩
      rw [accVal_modify_hi rl H L acc _ _ hs hr', ← hh, Dy.val_mul, Dy.val_mk]; simp
    · exact ⟨hs, by simp⟩
    · refine ⟨by rw [size_modify', hs], ?_⟩
      rw [accVal_modify_lo rl H L acc _ _ hs hr', ← hl, Dy.val_mul, Dy.val_mk]; simp
    · refine ⟨by rw [size_modify', hs], ?_⟩
      rw [accVal_modify_hi rl H L acc _ _ hs hr', ← hh, Dy.val_mul, Dy.val_mk]; simp
  | d :: ds, i, off, roff, zlo, zhi, odd, even, acc, hs, hr, hzh, hzl => by
    have hz : (fun t => H (t + 1 + i)) = fun t => H (t + (i + 1)) :=
      funext fun t => by rw [Nat.add_assoc, Nat.add_comm 1 i]
    have hzL : (fun t => L (t + 1 + i)) = fun t => L (t + (i + 1)) :=
      funext fun t => by rw [Nat.add_assoc, Nat.add_comm 1 i]
    have hRS := sizeL_pos (radL rad (i + 1) ds)
    simp only [crudeAcc, crudeSum, radL, List.tail_cons]
    rw [fold_add_sum_dy]
    by_cases hri : rad.getD i false = true
    · simp only [hri, if_true]
      simp only [radL, hri, if_true, sizeL_cons] at hr hzh hzl
      refine fold_invariant (fun m (a : Array Int) => a.size = 2 * sizeL rl ∧
          accVal rl H L a = accVal rl H L acc + ∑ j ∈ range m, (crudeSum p rad lo hi plo phi
            (i + 1) ds (off + j * sizeL ds) (zlo * powAt (plo.getD i #[]) (lo.getD i 0) j)
            (zhi * powAt (phi.getD i #[]) (hi.getD i 0) j) odd even).val) (d + 1) _ acc
          ⟨hs, by simp⟩ fun j hj a ⟨ha, hav⟩ => ?_
      have hjS : j * sizeL (radL rad (i + 1) ds) + sizeL (radL rad (i + 1) ds) ≤
          (d + 1) * sizeL (radL rad (i + 1) ds) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      obtain ⟨h1, h2⟩ := crudeAcc_spec p rad lo hi plo phi hplo hphi rl H L hH hL ds (i + 1)
        (off + j * sizeL ds) (roff + j * sizeL (radL rad (i + 1) ds))
        (zlo * powAt (plo.getD i #[]) (lo.getD i 0) j)
        (zhi * powAt (phi.getD i #[]) (hi.getD i 0) j) odd even a ha (by omega)
        (fun r hr' => by
          have := hzh (j * sizeL (radL rad (i + 1) ds) + r) (by omega)
          rw [monoL_cons_block _ _ _ _ hr', hz, Nat.zero_add, hH i hri] at this
          rw [Dy.val_mul', hphi, Dy.val_pow, Nat.add_assoc, ← this]; ring)
        (fun r hr' => by
          have := hzl (j * sizeL (radL rad (i + 1) ds) + r) (by omega)
          rw [monoL_cons_block _ _ _ _ hr', hzL, Nat.zero_add, hL i hri] at this
          rw [Dy.val_mul', hplo, Dy.val_pow, Nat.add_assoc, ← this]; ring)
      refine ⟨h1, ?_⟩
      rw [h2, hav, Finset.sum_range_succ]; ring
    · have hri' : rad.getD i false = false := by simpa using hri
      simp only [hri', Bool.false_eq_true, if_false]
      simp only [radL, hri', Bool.false_eq_true, if_false, sizeL_cons, Nat.zero_add,
        Nat.one_mul] at hr hzh hzl
      refine fold_invariant (fun m (a : Array Int) => a.size = 2 * sizeL rl ∧
          accVal rl H L a = accVal rl H L acc + ∑ j ∈ range m, (crudeSum p rad lo hi plo phi
            (i + 1) ds (off + j * sizeL ds) zlo zhi (odd || j % 2 == 1) (even || 0 < j)).val)
          (d + 1) _ acc ⟨hs, by simp⟩ fun j hj a ⟨ha, hav⟩ => ?_
      obtain ⟨h1, h2⟩ := crudeAcc_spec p rad lo hi plo phi hplo hphi rl H L hH hL ds (i + 1)
        (off + j * sizeL ds) roff zlo zhi (odd || j % 2 == 1) (even || 0 < j) a ha hr
        (fun r hr' => by
          have := hzh (0 * sizeL (radL rad (i + 1) ds) + r) (by omega)
          rw [monoL_cons_block _ _ _ _ hr', hz, pow_zero, one_mul, Nat.zero_mul,
            Nat.zero_add] at this
          exact this)
        (fun r hr' => by
          have := hzl (0 * sizeL (radL rad (i + 1) ds) + r) (by omega)
          rw [monoL_cons_block _ _ _ _ hr', hzL, pow_zero, one_mul, Nat.zero_mul,
            Nat.zero_add] at this
          exact this)
      refine ⟨h1, ?_⟩
      rw [h2, hav, Finset.sum_range_succ]; ring

theorem accVal_replicate (rl : List ℕ) (H L : ℕ → ℝ) (n : ℕ) :
    accVal rl H L (Array.replicate n 0) = 0 := by
  unfold accVal
  refine Finset.sum_eq_zero fun r _ => ?_
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> simp

theorem getD_extract (a : Array Int) (s e k : ℕ) (hk : s + k < e) (he : e ≤ a.size) :
    (a.extract s e).getD k 0 = a.getD (s + k) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [if_pos (by omega)]

/-- The checker's crude bound: an upper bound of `p` where the radius variables (`rad`) lie in
`[lo, hi]` (`0 ≤ lo`) and the others in `[-1, 1]` (only the variables of the layout matter). -/
theorem eval_le_crudeUpper (p : Poly) (rad : Array Bool) (lo hi : Array Dy) (y : ℕ → ℝ)
    (hrad : ∀ i < p.degs.size, rad.getD i false = true →
      0 ≤ (lo.getD i 0).val ∧ (lo.getD i 0).val ≤ y i ∧ y i ≤ (hi.getD i 0).val)
    (hcube : ∀ i < p.degs.size, rad.getD i false = false → |y i| ≤ 1) :
    p.eval y ≤ (crudeUpper p rad lo hi).val := by
  set rl := radL rad 0 p.degs.toList with hrl
  set R := sizeL rl with hR
  have h1 : (1 : Dy).val = 1 := by
    change ((1 : Int) : ℝ) * (2 : ℝ) ^ (0 : Int) = 1; simp
  let H : ℕ → ℝ := fun i => if rad.getD i false then (hi.getD i 0).val else 0
  let L : ℕ → ℝ := fun i => if rad.getD i false then (lo.getD i 0).val else 0
  let n := p.degs.size
  let plo := Array.ofFn (n := n) fun i => powTable (lo.getD i 0) (deg p.degs i)
  let phi := Array.ofFn (n := n) fun i => powTable (hi.getD i 0) (deg p.degs i)
  have hplo := fun i j => powAt_table 0 n (fun i => lo.getD i 0) (fun i => deg p.degs i) i j
  have hphi := fun i j => powAt_table 0 n (fun i => hi.getD i 0) (fun i => deg p.degs i) i j
  obtain ⟨hsz, hval⟩ := crudeAcc_spec p rad lo hi plo phi hplo hphi rl H L
    (fun i h => by simp only [H]; rw [if_pos h]) (fun i h => by simp only [L]; rw [if_pos h])
    p.degs.toList 0 0 0 1 1 false false (Array.replicate (2 * R) 0) (by simp [hR])
    (Nat.le_of_eq (Nat.zero_add _))
    (fun r _ => by simp only [h1, one_mul, Nat.zero_add, Nat.add_zero]; rfl)
    (fun r _ => by simp only [h1, one_mul, Nat.zero_add, Nat.add_zero]; rfl)
  set acc := crudeAcc p rad R 0 p.degs.toList rl 0 0 false false (Array.replicate (2 * R) 0)
  rw [accVal_replicate, zero_add] at hval
  have h0 := eval_le_crudeRef p rad lo hi y hrad hcube
  rw [crudeRef, Dy.val_mulPow2] at h0
  change p.eval y ≤ (crudeSum p rad lo hi plo phi 0 p.degs.toList 0 1 1 false false).val *
    2 ^ p.exp at h0
  rw [← hval] at h0
  have hlen : (⟨rl⟩ : Array ℕ).size = p.degs.size := by simp [hrl, length_radL]
  have hA := eval_le_crudeRef ⟨⟨rl⟩, p.exp, acc.extract 0 R⟩ rad lo hi H
    (fun i hi' hr => by
      obtain ⟨a, b, c⟩ := hrad i (by simpa [hlen] using hi') hr
      simp only [H, hr, if_true]; exact ⟨a, b.trans c, le_rfl⟩)
    (fun i _ hr => by simp only [H, hr, Bool.false_eq_true, if_false, abs_zero]; norm_num)
  have hB := eval_le_crudeRef ⟨⟨rl⟩, p.exp, acc.extract R (2 * R)⟩ rad lo hi L
    (fun i hi' hr => by
      obtain ⟨a, b, c⟩ := hrad i (by simpa [hlen] using hi') hr
      simp only [L, hr, if_true]; exact ⟨a, le_rfl, b.trans c⟩)
    (fun i _ hr => by simp only [L, hr, Bool.false_eq_true, if_false, abs_zero]; norm_num)
  have hsum : accVal rl H L acc * 2 ^ p.exp =
      Poly.eval ⟨⟨rl⟩, p.exp, acc.extract 0 R⟩ H +
        Poly.eval ⟨⟨rl⟩, p.exp, acc.extract R (2 * R)⟩ L := by
    rw [eval_eq, eval_eq, evalA_flat, evalA_flat, accVal, Finset.sum_mul, ← mul_add,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < sizeL rl := mem_range.mp hr
    simp only
    rw [getD_extract _ _ _ _ (by omega) (by omega), getD_extract _ _ _ _ (by omega) (by omega),
      Nat.zero_add]
    ring
  calc p.eval y ≤ accVal rl H L acc * 2 ^ p.exp := h0
    _ = _ := hsum
    _ ≤ _ := add_le_add hA hB
    _ = (crudeUpper p rad lo hi).val := by rw [crudeUpper, Dy.val_add']

/-- A constant layout: the value is the single coefficient. -/
theorem eval_of_size_eq_one (p : Poly) (h : size p.degs = 1) (z : ℕ → ℝ) :
    p.eval z = (⟨p.get 0, p.exp⟩ : Dy).val := by
  rw [eval_eq, evalA, evalL_flat, show sizeL p.degs.toList = 1 from h, Finset.sum_range_one,
    monoL_zero, Dy.val_mk]
  simp only [Nat.zero_add, mul_one]
  rw [mul_comm]; rfl

end Poly

end Nieuwland.HigherDimensions.Arith
