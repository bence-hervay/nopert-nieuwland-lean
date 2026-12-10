import HigherDimensions.Modules.Arith.BallBasic

/-!
# Fixed-point balls: bounds and division by a power of one variable

Soundness of `Code/Ball.lean`, part 2: the cube bounds `upper`/`lower` (`eval_le_upper`,
`lower_le_eval`), the box bound `crudeUpper` (`le_crudeUpper`), and `dropBelow`
(`dropBelow_holds`).
-/

/-! ## Bounds -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

theorem fold_add_sum_nat (n : ℕ) (g : ℕ → ℕ) :
    ((Nat.fold n (fun j _ acc => acc + g j) 0 : ℕ) : Int) = ∑ j ∈ range n, (g j : Int) :=
  fold_invariant (fun m (acc : ℕ) => (acc : Int) = ∑ j ∈ range m, (g j : Int)) n _ 0 (by simp)
    fun i _ acc h => by push_cast; rw [h, Finset.sum_range_succ]

namespace Ball

theorem midPoly_get (b : Ball) (k : ℕ) : (midPoly b).get k = b.midZ k := by
  show (b.mid.map fun w => (Word.dec w).toInt).getD k 0 = _
  rw [Word.getD_map b.mid (fun w => (Word.dec w).toInt) k Word.zero 0
    (by show (Word.dec Word.zero).toInt = 0; rw [Word.dec_zero, Int64.toInt_zero])]
  rfl

theorem neg_get (p : Poly) (k : ℕ) : (Poly.neg p).get k = -p.get k := by
  simp only [Poly.neg, Poly.get, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rcases h : p.coef[k]? with _ | w <;> simp

/-- The natural-number cube sums are Rust's sums of the midpoint and of its negation. -/
theorem boundSum_eq (b : Ball) : ∀ (ds : List ℕ) (off : ℕ) (odd : Bool),
    (boundSum b false ds off odd : Int) = Poly.boundSum (midPoly b) ds off odd ∧
    (boundSum b true ds off odd : Int) = Poly.boundSum (Poly.neg (midPoly b)) ds off odd
  | [], off, odd => by
    simp only [boundSum, Poly.boundSum, neg_get, midPoly_get]
    have hw : (Word.dec (b.mid.getD off Word.zero)).toInt = b.midZ off := rfl
    cases odd
    · simp only [Bool.false_eq_true, if_false, if_true, eq_self_iff_true, posW_eq, negW_eq, hw]
      simp
    · simp only [if_true, absW_eq, hw]; simp
  | d :: ds, off, odd => by
    simp only [boundSum, Poly.boundSum]
    rw [fold_add_sum_nat, fold_add_sum_nat, fold_add_sum, fold_add_sum]
    exact ⟨Finset.sum_congr rfl fun j _ => (boundSum_eq b ds _ _).1,
      Finset.sum_congr rfl fun j _ => (boundSum_eq b ds _ _).2⟩

theorem upper_val (b : Ball) : b.upper.val = (midPoly b).upper.val + b.err * 2 ^ b.exp := by
  simp only [upper, Poly.upper, Dy.val_mk, midPoly_get]
  rw [show (midPoly b).degs = b.degs from rfl, show (midPoly b).exp = b.exp from rfl,
    ← (boundSum_eq b _ 0 false).1]
  simp only [midZ]
  push_cast; ring

theorem lower_val (b : Ball) : b.lower.val = (midPoly b).lower.val - b.err * 2 ^ b.exp := by
  simp only [lower, Poly.lower, Poly.upper, Dy.val_neg, Dy.val_mk, neg_get, midPoly_get]
  rw [show (Poly.neg (midPoly b)).degs = b.degs from rfl,
    show (Poly.neg (midPoly b)).exp = b.exp from rfl, ← (boundSum_eq b _ 0 false).2]
  simp only [midZ]
  push_cast; ring

/-- An upper bound on the cube of every function the ball holds. -/
theorem eval_le_upper (b : Ball) (f : (ℕ → ℝ) → ℝ) (h : b.Holds f) (z : ℕ → ℝ)
    (hz : InCube b.degs.size z) : f z ≤ b.upper.val := by
  obtain ⟨c, hc, hf⟩ := h
  have hclose := abs_sub_midPoly_le b hc z 1 fun k _ =>
    abs_monoL_le_one _ _ _ (by simpa using hz)
  have hmid := Poly.eval_le_upper (midPoly b) z hz
  rw [hf z, upper_val]
  linarith [(abs_le.mp hclose).2]

/-- A lower bound on the cube of every function the ball holds. -/
theorem lower_le_eval (b : Ball) (f : (ℕ → ℝ) → ℝ) (h : b.Holds f) (z : ℕ → ℝ)
    (hz : InCube b.degs.size z) : b.lower.val ≤ f z := by
  obtain ⟨c, hc, hf⟩ := h
  have hclose := abs_sub_midPoly_le b hc z 1 fun k _ =>
    abs_monoL_le_one _ _ _ (by simpa using hz)
  have hmid := Poly.lower_le_eval (midPoly b) z hz
  rw [hf z, lower_val]
  linarith [(abs_le.mp hclose).1]

/-! ### The crude bound -/

/-- A monomial is at most the product of the bounds `B i ≥ 1` of `|z i|` to the degrees. -/
theorem abs_monoL_le_prod : ∀ (ds : List ℕ) (k : ℕ) (z B : ℕ → ℝ),
    (∀ i < ds.length, |z i| ≤ B i ∧ 1 ≤ B i) → k < sizeL ds →
      |monoL ds k z| ≤ ∏ i ∈ range ds.length, B i ^ ds.getD i 0
  | [], _, _, _, _, _ => by simp [monoL]
  | d :: ds, k, z, B, hB, hk => by
    have hS := sizeL_pos ds
    simp only [monoL, abs_mul, abs_pow, List.length_cons]
    rw [Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have hkd : k / sizeL ds ≤ d := by
      rw [sizeL_cons] at hk
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hS).mpr hk)
    obtain ⟨hz0, hB0⟩ := hB 0 (by simp)
    have ih := abs_monoL_le_prod ds (k % sizeL ds) (fun i => z (i + 1)) (fun i => B (i + 1))
      (fun i hi => hB (i + 1) (by simp; omega)) (Nat.mod_lt _ hS)
    have h1 : |z 0| ^ (k / sizeL ds) ≤ B 0 ^ d :=
      (pow_le_pow_left₀ (abs_nonneg _) hz0 _).trans (pow_le_pow_right₀ hB0 hkd)
    have hp : 0 ≤ ∏ i ∈ range ds.length, B (i + 1) ^ ds.getD i 0 :=
      Finset.prod_nonneg fun i hi => pow_nonneg (le_trans zero_le_one
        (hB (i + 1) (by simp at hi ⊢; omega)).2) _
    calc |z 0| ^ (k / sizeL ds) * |monoL ds (k % sizeL ds) fun i => z (i + 1)|
        ≤ B 0 ^ d * ∏ i ∈ range ds.length, B (i + 1) ^ ds.getD i 0 :=
          mul_le_mul h1 ih (abs_nonneg _) (pow_nonneg (le_trans zero_le_one hB0) _)
      _ = _ := by ring

theorem val_maxOne (x : Dy) : (maxOne x).val = max 1 x.val := by
  unfold maxOne
  split_ifs with h
  · rw [Dy.ble_iff] at h
    have : (Dy.mk 1 0).val = 1 := by simp
    rw [this] at h ⊢; exact (max_eq_left h).symm
  · rw [Dy.ble_iff] at h
    have : (Dy.mk 1 0).val = 1 := by simp
    rw [this] at h; exact (max_eq_right (le_of_lt (not_le.mp h))).symm

/-- The crude bound of every function the ball holds. -/
theorem le_crudeUpper (b : Ball) (rad : Array Bool) (lo hi : Array Dy) (u : Dy)
    (hu : b.crudeUpper rad lo hi = some u) (f : (ℕ → ℝ) → ℝ) (h : b.Holds f) (y : ℕ → ℝ)
    (hrad : ∀ i < b.degs.size, rad.getD i false = true →
      0 ≤ (lo.getD i 0).val ∧ (lo.getD i 0).val ≤ y i ∧ y i ≤ (hi.getD i 0).val)
    (hcube : ∀ i < b.degs.size, rad.getD i false = false → |y i| ≤ 1) : f y ≤ u.val := by
  unfold crudeUpper at hu
  rcases hr : reduce b 31 with _ | b'
  · simp [hr] at hu
  simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hu
  subst hu
  obtain ⟨hb', -, hd⟩ := reduce_holds b 31 b' hr f h
  rw [← hd] at hrad hcube
  obtain ⟨c, hc, hf⟩ := hb'
  let B : ℕ → ℝ := fun i => if rad.getD i false then max 1 (hi.getD i 0).val else 1
  have hB : ∀ i < b'.degs.toList.length, |y i| ≤ B i ∧ 1 ≤ B i := by
    intro i hi
    have hi' : i < b'.degs.size := by simpa using hi
    by_cases hri : rad.getD i false = true
    · obtain ⟨h0, h1, h2⟩ := hrad i hi' hri
      simp only [B, hri, if_true]
      exact ⟨by rw [abs_of_nonneg (h0.trans h1)]; exact h2.trans (le_max_right _ _),
        le_max_left _ _⟩
    · have hri' : rad.getD i false = false := by simpa using hri
      simp only [B, hri', Bool.false_eq_true, if_false]
      exact ⟨hcube i hi' hri', le_rfl⟩
  have hM : (Nat.fold b'.degs.size (fun i _ (acc : Dy) =>
      if rad.getD i false then acc * (maxOne (hi.getD i 0)).pow (deg b'.degs i) else acc)
      ⟨1, 0⟩).val = ∏ i ∈ range b'.degs.toList.length, B i ^ b'.degs.toList.getD i 0 := by
    rw [Array.length_toList]
    refine fold_invariant (fun m (acc : Dy) => acc.val = ∏ i ∈ range m,
        B i ^ b'.degs.toList.getD i 0) _ _ _ (by simp) fun i _ acc hacc => ?_
    rw [Finset.prod_range_succ, ← hacc]
    have hgd : b'.degs.toList.getD i 0 = deg b'.degs i := by
      simp [deg, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    rw [hgd]
    by_cases hri : rad.getD i false = true
    · simp only [hri, if_true, B, Dy.val_mul', Dy.val_pow, val_maxOne]
    · have hri' : rad.getD i false = false := by simpa using hri
      simp only [hri', Bool.false_eq_true, if_false, B, one_pow, mul_one]
  have hclose := abs_sub_midPoly_le b' hc y _ fun k hk =>
    abs_monoL_le_prod _ k y B hB hk
  have hmid := Poly.eval_le_crudeUpper (midPoly b') rad lo hi y hrad hcube
  rw [hf y, Dy.val_add', Dy.val_mul', hM]
  have : (Dy.mk b'.err b'.exp).val = b'.err * 2 ^ b'.exp := by simp
  rw [this]
  linarith [(abs_le.mp hclose).2]

end Ball

end Nieuwland.HigherDimensions.Arith

/-! ## Division by a power of one variable -/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout Poly

/-- Division on the real-coefficient fibre: if the polynomial is `z_i ^ k * f` as a function, with
`f` continuous along the lines in `z_i`, then its terms of degree at least `k` in `z_i`, divided by
`z_i ^ k`, give `f`. -/
theorem fibre_drop_of_eq (pre post : List ℕ) (d k : ℕ) (c : ℕ → ℝ) (f : (ℕ → ℝ) → ℝ)
    (hf : ∀ z, fibre pre post d c z (fun j => z pre.length ^ j) = z pre.length ^ k * f z)
    (hc : ∀ z, Continuous fun t => f (Function.update z pre.length t)) (z : ℕ → ℝ) :
    fibre pre post d c z (fun j => if k ≤ j then z pre.length ^ (j - k) else 0) = f z := by
  set i := pre.length
  set G : ℕ → ℝ := fun j => ∑ a ∈ range (sizeL pre), monoL pre a z *
    evalL post c ((a * (d + 1) + j) * sizeL post) (fun t => z (t + pre.length + 1))
  have hF : ∀ t (φ : ℕ → ℝ), fibre pre post d c (Function.update z i t) φ =
      ∑ j ∈ range (d + 1), φ j * G j := by
    intro t φ
    rw [fibre_update, fibre_eq_sum]
  set D : ℝ → ℝ := fun t => ∑ j ∈ range (d + 1), (if k ≤ j then t ^ (j - k) else 0) * G j
  have hline : ∀ t, ∑ j ∈ range k, (if j < d + 1 then G j else 0) * t ^ j =
      t ^ k * (f (Function.update z i t) - D t) := by
    intro t
    have hs := hf (Function.update z i t)
    simp only [Function.update_self] at hs
    rw [hF] at hs
    have e : ∑ j ∈ range k, (if j < d + 1 then G j else 0) * t ^ j =
        ∑ j ∈ range (d + 1), (if j < k then t ^ j else 0) * G j := by
      simp only [ite_mul, zero_mul, mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have : (range k).filter (· < d + 1) = (range (d + 1)).filter (· < k) := by
        ext j; simp; omega
      rw [this]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j ∈ range (d + 1), t ^ j * G j =
        ∑ j ∈ range (d + 1), (if j < k then t ^ j else 0) * G j + t ^ k * D t := by
      simp only [D, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      all_goals first
        | omega
        | (rw [← pow_add, Nat.add_sub_cancel' (by omega)])
        | (rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]; ring)
        | ring
    rw [e, mul_sub]
    linarith
  have hcD : Continuous D := by
    refine continuous_finset_sum _ fun j _ => Continuous.mul ?_ continuous_const
    split_ifs
    · fun_prop
    · exact continuous_const
  have hzero := coeff_eq_zero_of_eq_pow_mul k _ _ ((hc z).sub hcD) hline
  have hoff : Set.EqOn (fun t => f (Function.update z i t)) D {0}ᶜ := by
    intro t ht
    have ht : t ≠ 0 := ht
    have h1 := hline t
    have h2 : ∑ j ∈ range k, (if j < d + 1 then G j else 0) * t ^ j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hzero j (by simpa using hj), zero_mul]
    rw [h2] at h1
    have := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ ht)
    simp only
    linarith
  have := congrFun (Continuous.ext_on (dense_compl_singleton 0) (hc z) hcD hoff) (z i)
  rw [Function.update_eq_self] at this
  rw [fibre_eq_sum]
  exact this.symm

/-- Keeping the blocks of degree at least `k` and shifting them down does not increase a sum of
nonnegative terms. -/
theorem sum_shift_le (d k : ℕ) (H : ℕ → ℝ) (hH : ∀ j, 0 ≤ H j) :
    ∑ j ∈ range (d - k + 1), (if k + j ≤ d then H (k + j) else 0) ≤ ∑ j ∈ range (d + 1), H j := by
  by_cases hk : k ≤ d
  · have e : ∑ j ∈ range (d + 1), H j =
        ∑ j ∈ range k, H j + ∑ j ∈ range (d - k + 1), H (k + j) := by
      rw [← Finset.sum_range_add, show k + (d - k + 1) = d + 1 by omega]
    rw [e, Finset.sum_congr rfl fun j hj => if_pos (by simp at hj; omega)]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ range k) => hH j]
  · rw [show d - k + 1 = 1 by omega, Finset.sum_range_one, if_neg (by omega)]
    exact Finset.sum_nonneg fun j _ => hH j

theorem sum_drop_le (A d k S : ℕ) (F G : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (hG : ∀ a < A, ∀ j < d - k + 1, ∀ r < S, G ((a * (d - k + 1) + j) * S + r) =
      if k + j ≤ d then F ((a * (d + 1) + (k + j)) * S + r) else 0) :
    ∑ m ∈ range (A * ((d - k + 1) * S)), G m ≤ ∑ n ∈ range (A * ((d + 1) * S)), F n := by
  rw [sum_range_mul, sum_range_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [sum_range_mul, sum_range_mul]
  have e : ∀ j ∈ range (d - k + 1), ∑ r ∈ range S, G (a * ((d - k + 1) * S) + (j * S + r)) =
      if k + j ≤ d then ∑ r ∈ range S, F (a * ((d + 1) * S) + ((k + j) * S + r)) else 0 := by
    intro j hj
    have e1 : ∀ r ∈ range S, G (a * ((d - k + 1) * S) + (j * S + r)) =
        if k + j ≤ d then F (a * ((d + 1) * S) + ((k + j) * S + r)) else 0 := by
      intro r hr
      rw [show a * ((d - k + 1) * S) + (j * S + r) = (a * (d - k + 1) + j) * S + r by ring,
        hG a (Finset.mem_range.mp ha) j (Finset.mem_range.mp hj) r (Finset.mem_range.mp hr),
        show (a * (d + 1) + (k + j)) * S + r = a * ((d + 1) * S) + ((k + j) * S + r) by ring]
    rw [Finset.sum_congr rfl e1]
    split_ifs
    · rfl
    · simp
  rw [Finset.sum_congr rfl e]
  exact sum_shift_le d k (fun j => ∑ r ∈ range S, F (a * ((d + 1) * S) + (j * S + r)))
    fun j => Finset.sum_nonneg fun r _ => hF _

namespace Ball

theorem dropBelow_midZ (b : Ball) (i k a j r : ℕ) (ha : a < sizeL (preL (midPoly b) i))
    (hj : j < deg b.degs i - k + 1) (hr : r < sizeL (postL (midPoly b) i)) :
    (dropBelow b i k).midZ ((a * (deg b.degs i - k + 1) + j) * sizeL (postL (midPoly b) i) + r) =
      if k + j ≤ deg b.degs i then
        b.midZ ((a * (deg b.degs i + 1) + (k + j)) * sizeL (postL (midPoly b) i) + r) else 0 := by
  simp only [dropBelow, midZ, get, deg_pad]
  rw [show inner (pad b.degs (i + 1)) i = sizeL (postL (midPoly b) i) from rfl,
    show outer (pad b.degs (i + 1)) i = sizeL (preL (midPoly b) i) from rfl,
    build3_getD _ _ _ _ a j r ha hj hr]
  split_ifs
  · rfl
  · rw [Word.dec_zero]; rfl

/-- Division of a held function by `z_i ^ k`: the quotient, when continuous along the lines in
`z_i`, is held by `dropBelow`.

Proof steps:
* The ghost coefficients: the blocks of degree at least `k`, shifted down
* The norm
* The error
* The value -/
theorem dropBelow_holds (b : Ball) (i k : ℕ) (f g : (ℕ → ℝ) → ℝ) (h : b.Holds f)
    (hfg : ∀ z, f z = z i ^ k * g z)
    (hc : ∀ z, Continuous fun t => g (Function.update z i t)) :
    (dropBelow b i k).Holds g := by
  obtain ⟨c, ⟨hn, he⟩, hf⟩ := h
  set P := midPoly b
  set pre := preL P i
  set post := postL P i
  set d := deg b.degs i
  set S := sizeL post
  have hpl : pre.length = i := preL_length P i
  have hsplit : (pad b.degs (i + 1)).toList = pre ++ d :: post := pad_split P i
  have hdeg : (dropBelow b i k).degs = (pad b.degs (i + 1)).set! i (d - k) := by
    simp only [dropBelow, deg_pad]; rfl
  have hset : (dropBelow b i k).degs.toList = pre ++ (d - k) :: post := by
    rw [hdeg, toList_set!, hsplit, List.set_append, hpl]; simp
  have hsz : size (dropBelow b i k).degs = sizeL pre * ((d - k + 1) * S) := by
    rw [size, hset, sizeL_append, sizeL_cons]
  have hsz0 : size b.degs = sizeL pre * ((d + 1) * S) := by
    have : sizeL (pad b.degs (i + 1)).toList = sizeL b.degs.toList := by
      rw [pad_toList, sizeL_append, sizeL_replicate_zero, Nat.mul_one]
    rw [size, ← this, hsplit, sizeL_append, sizeL_cons]
  have hexp : (dropBelow b i k).exp = b.exp := rfl
  have herr : (dropBelow b i k).err = b.err := rfl
  have hnorm : (dropBelow b i k).norm = b.norm := rfl
  let c' : ℕ → ℝ := fun m => if k + m / S % (d - k + 1) ≤ d then
    c ((m / S / (d - k + 1) * (d + 1) + (k + m / S % (d - k + 1))) * S + m % S) else 0
  have hc' : ∀ a j r, j < d - k + 1 → r < S → c' ((a * (d - k + 1) + j) * S + r) =
      if k + j ≤ d then c ((a * (d + 1) + (k + j)) * S + r) else 0 := by
    intro a j r hj hr
    simp only [c']
    rw [mul_add_div' _ S r hr, mul_add_mod' _ S r hr, mul_add_mod' a _ j hj,
      mul_add_div' a _ j hj]
  have hmz : ∀ a j r, a < sizeL pre → j < d - k + 1 → r < S →
      (dropBelow b i k).midZ ((a * (d - k + 1) + j) * S + r) =
        if k + j ≤ d then b.midZ ((a * (d + 1) + (k + j)) * S + r) else 0 :=
    dropBelow_midZ b i k
  refine ⟨c', ⟨?_, ?_⟩, fun z => ?_⟩
  · rw [hnorm]
    have key := sum_drop_le (sizeL pre) d k S (fun n => |(b.midZ n : ℝ)|)
      (fun m => |((dropBelow b i k).midZ m : ℝ)|) (fun n => abs_nonneg _)
      fun a ha j hj r hr => by
        rw [hmz a j r ha hj hr]
        split_ifs <;> simp
    rw [← hsz, ← hsz0] at key
    have hn' : (∑ k ∈ range (size b.degs), |(b.midZ k : ℝ)|) ≤ b.norm := by
      have : ((∑ k ∈ range (size b.degs), (b.midZ k).natAbs : ℕ) : ℝ) ≤ b.norm := by
        exact_mod_cast hn
      push_cast at this
      simpa [Nat.cast_natAbs] using this
    have : ((∑ m ∈ range (size (dropBelow b i k).degs), ((dropBelow b i k).midZ m).natAbs : ℕ)
        : ℝ) ≤ b.norm := by
      push_cast
      simp only [Nat.cast_natAbs, Int.cast_abs]
      linarith
    exact_mod_cast this
  · rw [hexp, herr]
    have key := sum_drop_le (sizeL pre) d k S (fun n => |(b.midZ n : ℝ) * 2 ^ b.exp - c n|)
      (fun m => |((dropBelow b i k).midZ m : ℝ) * 2 ^ b.exp - c' m|) (fun n => abs_nonneg _)
      fun a ha j hj r hr => by
        rw [hmz a j r ha hj hr, hc' a j r hj hr]
        split_ifs <;> simp
    rw [← hsz, ← hsz0] at key
    exact key.trans he
  · have hfz : ∀ y, fibre pre post d c y (fun j => y pre.length ^ j) = y pre.length ^ k * g y := by
      intro y
      rw [hpl, ← hfg, hf, ← evalL_append_zeros _ (i + 1 - b.degs.size), ← pad_toList, hsplit,
        evalL_split, hpl]
    have hc2 : ∀ y, Continuous fun t => g (Function.update y pre.length t) := by
      rw [hpl]; exact hc
    rw [hset, evalL_split, ← fibre_drop_of_eq pre post d k c g hfz hc2 z]
    rw [fibre_map pre post d (d - k) c c' (fun k' j => if j = k' + k then 1 else 0)]
    · refine fibre_congr _ _ _ _ _ fun j hj => ?_
      by_cases hkj : k ≤ j
      · rw [if_pos hkj, Finset.sum_eq_single (j - k)]
        · rw [if_pos (by omega)]; ring
        · intro k' _ hk'
          rw [if_neg (by omega)]; ring
        · intro hk'; simp at hk'; omega
      · have hne : ∀ k', ¬ (j = k' + k) := fun k' => by omega
        simp only [if_neg hkj, hne, if_false, mul_zero, zero_mul, Finset.sum_const_zero]
    · intro a ha k' hk' r hr
      rw [hc' a k' r (by omega) hr]
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' (range (d + 1)) (k' + k)]
      simp only [Finset.mem_range, Nat.add_comm k' k]
      split_ifs <;> first | rfl | omega

end Ball

end Nieuwland.HigherDimensions.Arith
