import HigherDimensions.Modules.Arith.LayoutLemmas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Soundness of the exact polynomial engine

The value of every operation of `Poly` (`Code/Poly.lean`):

* ring operations: `eval_const`, `eval_neg`, `eval_scale`, `eval_add`, `eval_sub`, `eval_axpy`,
  `eval_mul`, `eval_mono`, `eval_var`, `eval_mulMono`, `eval_widen`, `eval_lin`;
* substitutions: `eval_fibreMap` (the kernel), `eval_shiftVar` (`z_i ↦ c + h z_i`),
  `eval_halfShift`, `eval_shiftAll`;
* division by a power of one variable: `eval_split_dropBelow`
  (`p = z_i^k * dropBelow p i k + truncBelow p i k`, always) and `eval_dropBelow` (exact division
  when `lowZero p i k`).
-/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

namespace Poly

theorem eval_eq (p : Poly) (z : ℕ → ℝ) : p.eval z = 2 ^ p.exp * evalA p.degs.toList p.coef z := rfl

/-! ### Array facts -/

theorem getD_map_zero (a : Array Int) (f : Int → Int) (hf : f 0 = 0) (k : ℕ) :
    (a.map f).getD k 0 = f (a.getD k 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[k]? <;> simp [hf]

theorem getD_ofFn (n : ℕ) (f : Fin n → Int) (k : ℕ) (hk : k < n) :
    (Array.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  simp [Array.getD_eq_getD_getElem?, hk]

theorem evalA_map (ds : List ℕ) (a : Array Int) (f : Int → Int) (hf : f 0 = 0) (z : ℕ → ℝ) :
    evalA ds (a.map f) z = evalL ds (fun k => (f (a.getD k 0) : ℝ)) 0 z := by
  unfold evalA; simp only [getD_map_zero a f hf]

theorem evalA_map_lin (ds : List ℕ) (a : Array Int) (f : Int → Int) (s : ℝ)
    (hf : ∀ x, (f x : ℝ) = s * x) (z : ℕ → ℝ) : evalA ds (a.map f) z = s * evalA ds a z := by
  have h0 : f 0 = 0 := by have := hf 0; simp at this; exact_mod_cast this
  unfold evalA
  rw [← evalL_smul]
  exact evalL_congr ds 0 (fun k _ => by rw [getD_map_zero a f h0, hf]) z

theorem pad_toList (degs : Array ℕ) (n : ℕ) :
    (pad degs n).toList = degs.toList ++ List.replicate (n - degs.size) 0 := by
  unfold pad; split_ifs with h
  · simp
  · simp [show n - degs.size = 0 by omega]

theorem evalA_pad (degs : Array ℕ) (n : ℕ) (a : Array Int) (z : ℕ → ℝ) :
    evalA (pad degs n).toList a z = evalA degs.toList a z := by
  unfold evalA; rw [pad_toList, evalL_append_zeros]

theorem size_pad (degs : Array ℕ) (n : ℕ) : (pad degs n).size = max degs.size n := by
  unfold pad; split_ifs with h <;> simp <;> omega

theorem pad_of_le (degs : Array ℕ) (n : ℕ) (h : n ≤ degs.size) : pad degs n = degs := by
  unfold pad; simp [show ¬ degs.size < n by omega]

theorem getElem_pad_toList (degs : Array ℕ) (n i : ℕ) (h : i < (pad degs n).toList.length) :
    (pad degs n).toList[i] = degs.getD i 0 := by
  have h2 : (pad degs n).toList[i]? = some (degs.getD i 0) := by
    have hl := h
    rw [pad_toList] at hl ⊢
    rw [List.getElem?_append]
    simp only [Array.length_toList, List.length_append, List.length_replicate] at hl ⊢
    by_cases h' : i < degs.size
    · simp [h', Array.getD_eq_getD_getElem?]
    · simp only [h', if_false, List.getElem?_replicate, Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_eq_none (by omega)]
      simp; omega
  rw [List.getElem?_eq_getElem h] at h2
  exact Option.some.inj h2

theorem getElem!_eq (a : Array ℕ) (k : ℕ) (h : k < a.size) : a[k]! = a[k] := by
  simp [getElem!_pos a k h]


/-- The blocks of `remapA`: `j * se` added to the block below, for `j ≤ d`. -/
theorem blocks_getElem? (sub : Array ℕ) (se d k : ℕ) (hk : k < (d + 1) * sub.size) :
    (Nat.fold (d + 1) (fun j _ acc => acc ++ sub.map (· + j * se)) #[]).toList[k]? =
      sub.toList[k % sub.size]?.map (· + k / sub.size * se) := by
  have hS : 0 < sub.size := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  rw [fold_toList (fun j => (sub.map (· + j * se)).toList) _ _ _ fun i h acc => by simp]
  rw [Array.toList_empty, List.nil_append]
  conv_lhs => rw [← Nat.div_add_mod k sub.size, Nat.mul_comm]
  rw [getElem?_flatMap_range sub.size _ (fun i => by simp) (k / sub.size) (k % sub.size)
    (Nat.mod_lt _ hS) (d + 1) ((Nat.div_lt_iff_lt_mul hS).mpr hk)]
  simp

theorem blocks_size (sub : Array ℕ) (se d : ℕ) :
    (Nat.fold (d + 1) (fun j _ acc => acc ++ sub.map (· + j * se)) #[]).size =
      (d + 1) * sub.size := by
  rw [← Array.length_toList, fold_toList (fun j => (sub.map (· + j * se)).toList) _ _ _
    fun i h acc => by simp, Array.toList_empty, List.nil_append,
    length_flatMap_range sub.size _ (fun i => by simp)]

theorem remapA_spec : ∀ (fl tl : List ℕ), (remapA fl tl).size = sizeL fl ∧
    ∀ k < sizeL fl, (remapA fl tl).toList[k]? = some (remapL fl tl k)
  | [], tl => by simp [remapA, remapL]
  | d :: ds, tl => by
    obtain ⟨hs, hg⟩ := remapA_spec ds tl.tail
    have hS := sizeL_pos ds
    rcases tl with _ | ⟨e, es⟩
    · simp only [List.tail_nil] at hs hg
      simp only [remapA, List.tail_nil]
      refine ⟨by rw [blocks_size, hs, sizeL_cons], fun k hk => ?_⟩
      rw [blocks_getElem? _ _ _ _ (by rw [hs]; rwa [sizeL_cons] at hk), hs,
        hg _ (Nat.mod_lt _ hS)]
      simp [remapL]
    · simp only [List.tail_cons] at hs hg
      simp only [remapA, List.tail_cons]
      refine ⟨by rw [blocks_size, hs, sizeL_cons], fun k hk => ?_⟩
      rw [blocks_getElem? _ _ _ _ (by rw [hs]; rwa [sizeL_cons] at hk), hs,
        hg _ (Nat.mod_lt _ hS)]
      simp [remapL, Nat.add_comm]

theorem remap_getElem! (fr tg : Array ℕ) (k : ℕ) (hk : k < sizeL fr.toList) :
    (remap fr tg)[k]! = remapL fr.toList tg.toList k := by
  obtain ⟨hs, hg⟩ := remapA_spec fr.toList tg.toList
  have hk' : k < (remapA fr.toList tg.toList).size := by rw [hs]; exact hk
  show (remapA fr.toList tg.toList)[k]! = _
  rw [getElem!_eq _ _ hk']
  have := hg k hk
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hk'] at this
  exact Option.some.inj this

/-! ### Constants, negation, scaling -/

@[simp] theorem eval_const (c : Dy) (z : ℕ → ℝ) : (const c).eval z = c.val := by
  simp [eval_eq, evalA, const, evalL, Dy.val, Array.getD_eq_getD_getElem?, mul_comm]

@[simp] theorem eval_ofNat (n : ℕ) (z : ℕ → ℝ) : (OfNat.ofNat n : Poly).eval z = n := by
  show (const ⟨n, 0⟩).eval z = n
  simp

@[simp] theorem eval_neg (p : Poly) (z : ℕ → ℝ) : p.neg.eval z = -p.eval z := by
  simp only [eval_eq, neg]
  rw [evalA_map_lin _ _ _ (-1) (fun x => by push_cast; ring)]
  ring

@[simp] theorem eval_neg' (p : Poly) (z : ℕ → ℝ) : (-p).eval z = -p.eval z := eval_neg p z

@[simp] theorem eval_scale (c : Dy) (p : Poly) (z : ℕ → ℝ) :
    (scale c p).eval z = c.val * p.eval z := by
  simp only [eval_eq, scale]
  rw [evalA_map_lin _ _ _ (c.man : ℝ) (fun x => by rw [mulZ_eq]; push_cast; ring),
    zpow_add₀ two_ne_zero]
  unfold Dy.val; ring

theorem eval_rescale (p : Poly) (e : Int) (h : e ≤ p.exp) (z : ℕ → ℝ) :
    (p.rescale e).eval z = p.eval z := by
  simp only [eval_eq, rescale]
  rw [evalA_map_lin _ _ _ ((2 : ℝ) ^ (p.exp - e).toNat)
    (fun x => by rw [shl_eq]; push_cast; ring), ← mul_assoc, ← zpow_natCast,
    ← zpow_add₀ two_ne_zero]
  congr 2; omega

/-! ### Sums -/

theorem eval_addSame (p q : Poly) (e : Int) (hd : q.degs = p.degs) (hp : e ≤ p.exp) (hq : e ≤ q.exp)
    (z : ℕ → ℝ) : (addSame p q e).eval z = p.eval z + q.eval z := by
  have key : ∀ (x : Int) (s : ℕ), ((shl x s (pow2 s) : Int) : ℝ) = 2 ^ s * x := by
    intro x s; rw [shl_eq]; push_cast; ring
  simp only [eval_eq, addSame, hd]
  unfold evalA
  rw [evalL_congr _ 0 (c' := fun k => 2 ^ (p.exp - e).toNat * (p.coef.getD k 0 : ℝ) +
      2 ^ (q.exp - e).toNat * (q.coef.getD k 0 : ℝ)) (fun k hk => by
        rw [Nat.zero_add, getD_ofFn (size p.degs) _ k hk, addZ_eq]; push_cast [key]; rfl),
    evalL_add, evalL_smul, evalL_smul]
  have h1 : (2 : ℝ) ^ e * 2 ^ (p.exp - e).toNat = 2 ^ p.exp := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have h2 : (2 : ℝ) ^ e * 2 ^ (q.exp - e).toNat = 2 ^ q.exp := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]

/-- `widen` keeps the value when the new layout dominates. -/
theorem eval_widen (p : Poly) (degs : Array ℕ) (h : ∀ i, deg p.degs i ≤ deg degs i) (z : ℕ → ℝ) :
    (p.widen degs).eval z = p.eval z := by
  set n := max p.degs.size degs.size
  set fl := pad p.degs n
  set tl := pad degs n
  have hfl : fl.toList.length = n := by simp [fl, size_pad]; omega
  have htl : tl.toList.length = n := by simp [tl, size_pad]; omega
  have hdom : Dom3 fl.toList (List.replicate n 0) tl.toList :=
    dom3_of_getElem _ _ _ (by rw [hfl, htl]) (by simp [htl]) fun i hi => by
      rw [getElem_pad_toList, List.getElem_replicate, getElem_pad_toList]
      simpa [deg] using h i
  have hsc := evalA_scatter tl.toList (Array.replicate (size tl) 0) (size fl)
    (fun k => (remap fl tl)[k]!) p.get z (by simp [size]) fun k hk => by
      rw [remap_getElem! _ _ _ hk]
      simpa [remapL_zero] using (remapL_mul tl.toList _ _ hdom k 0 hk
        (by simp [sizeL_replicate_zero]) z).1
  simp only [eval_eq, widen]
  show 2 ^ p.exp * evalA tl.toList _ z = _
  rw [hsc.2, evalA_replicate_zero, zero_add, ← evalA_pad p.degs n, evalA, evalL_flat]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < sizeL fl.toList := Finset.mem_range.mp hk
  rw [remap_getElem! _ _ _ hk']
  have := (remapL_mul tl.toList _ _ hdom k 0 hk' (by simp [sizeL_replicate_zero]) z).2
  rw [remapL_zero, Nat.add_zero, monoL_zero, mul_one] at this
  rw [this, Nat.zero_add]; rfl

theorem deg_join_left (a b : Array ℕ) (i : ℕ) : deg a i ≤ deg (join a b) i := by
  simp only [deg, join, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : i < max a.size b.size
  · simp [h]
  · have : ¬ i < a.size := by omega
    simp [h, this]

theorem deg_join_right (a b : Array ℕ) (i : ℕ) : deg b i ≤ deg (join a b) i := by
  simp only [deg, join, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : i < max a.size b.size
  · simp [h]
  · have : ¬ i < b.size := by omega
    simp [h, this]

theorem widen_degs (p : Poly) (degs : Array ℕ) (h : p.degs.size ≤ degs.size) :
    (p.widen degs).degs = degs := by
  simp only [widen]
  exact pad_of_le degs _ (by omega)

@[simp] theorem eval_add (p q : Poly) (z : ℕ → ℝ) : (add p q).eval z = p.eval z + q.eval z := by
  unfold add
  split_ifs with h
  · have h' : p.degs = q.degs := by simpa using h
    exact eval_addSame p q _ h'.symm (min_le_left _ _) (min_le_right _ _) z
  · have hj : (join p.degs q.degs).size = max p.degs.size q.degs.size := by simp [join]
    rw [eval_addSame _ _ _ (by rw [widen_degs _ _ (by omega), widen_degs _ _ (by omega)])
      (by simp [widen]) (by simp [widen]), eval_widen _ _ (deg_join_left _ _),
      eval_widen _ _ (deg_join_right _ _)]

@[simp] theorem eval_add' (p q : Poly) (z : ℕ → ℝ) : (p + q).eval z = p.eval z + q.eval z :=
  eval_add p q z

@[simp] theorem eval_sub (p q : Poly) (z : ℕ → ℝ) : (sub p q).eval z = p.eval z - q.eval z := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_sub' (p q : Poly) (z : ℕ → ℝ) : (p - q).eval z = p.eval z - q.eval z :=
  eval_sub p q z

@[simp] theorem eval_axpy (p : Poly) (c : Dy) (q : Poly) (z : ℕ → ℝ) :
    (axpy p c q).eval z = p.eval z + c.val * q.eval z := by
  simp [axpy]

end Poly

end Nieuwland.HigherDimensions.Arith

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

/-- A fold that adds `g j` for `j < n`. -/
theorem fold_add_sum (n : ℕ) (g : ℕ → Int) :
    Nat.fold n (fun j _ acc => acc + g j) 0 = ∑ j ∈ range n, g j :=
  fold_invariant (fun m acc => acc = ∑ j ∈ range m, g j) n _ 0 (by simp)
    fun i _ acc h => by rw [h, Finset.sum_range_succ]

namespace Poly

/-! ### Products -/

theorem dom3_mul (p q : Poly) :
    Dom3 (pad p.degs (max p.degs.size q.degs.size)).toList
      (pad q.degs (max p.degs.size q.degs.size)).toList
      (Layout.add (pad p.degs (max p.degs.size q.degs.size))
        (pad q.degs (max p.degs.size q.degs.size))).toList := by
  refine dom3_of_getElem _ _ _ ?_ ?_ ?_
  · simp only [Array.length_toList, size_pad, Layout.add, Array.size_ofFn]; omega
  · simp only [Array.length_toList, size_pad, Layout.add, Array.size_ofFn]; omega
  · intro i hi
    have hn : i < max p.degs.size q.degs.size := by
      simpa [Layout.add, size_pad] using hi
    have h1 : i < (pad p.degs (max p.degs.size q.degs.size)).size := by rw [size_pad]; omega
    have h2 : i < (pad q.degs (max p.degs.size q.degs.size)).size := by rw [size_pad]; omega
    simp only [Layout.add, Array.toList_ofFn, List.getElem_ofFn, Array.getElem_toList,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
      Option.getD_some, le_refl]

theorem evalA_flat (ds : List ℕ) (a : Array Int) (z : ℕ → ℝ) :
    evalA ds a z = ∑ k ∈ range (sizeL ds), (a.getD k 0 : ℝ) * monoL ds k z := by
  rw [evalA, evalL_flat]; simp

/-- The inner step of `Poly.mul` (the products with one coefficient `a` of the first factor). -/
def mulInner (q : Poly) (dp dq dr : Array ℕ) (k₁ : ℕ) (a : Int) (k₂ : ℕ) (acc : Array Int) :
    Array Int :=
  let b := q.get k₂
  if b == 0 then acc else acc.modify ((remap dp dr)[k₁]! + (remap dq dr)[k₂]!) (· + a * b)

/-- The outer step of `Poly.mul`. -/
def mulOuter (p q : Poly) (dp dq dr : Array ℕ) (k₁ : ℕ) (acc : Array Int) : Array Int :=
  let a := p.get k₁
  if a == 0 then acc else Nat.fold (size dq) (fun k₂ _ acc => mulInner q dp dq dr k₁ a k₂ acc) acc

theorem mul_coef_eval (p q : Poly) (dp dq dr : Array ℕ) (hdom : Dom3 dp.toList dq.toList dr.toList)
    (z : ℕ → ℝ) :
    evalA dr.toList (Nat.fold (size dp) (fun k₁ _ acc => mulOuter p q dp dq dr k₁ acc)
      (Array.replicate (size dr) 0)) z = evalA dp.toList p.coef z * evalA dq.toList q.coef z := by
  rw [evalA_flat dp.toList, evalA_flat dq.toList, Finset.sum_mul]
  have key := fold_invariant (fun m (acc : Array Int) => acc.size = sizeL dr.toList ∧
      evalA dr.toList acc z = ∑ k₁ ∈ range m, (p.get k₁ : ℝ) * monoL dp.toList k₁ z *
        ∑ k₂ ∈ range (sizeL dq.toList), (q.get k₂ : ℝ) * monoL dq.toList k₂ z) (size dp)
    (fun k₁ _ acc => mulOuter p q dp dq dr k₁ acc)
    (Array.replicate (size dr) 0) ⟨by simp [size], by simp [evalA_replicate_zero]⟩
    fun k₁ hk₁ acc ⟨hs, hv⟩ => by
      simp only [mulOuter]
      by_cases ha : p.get k₁ = 0
      · simp only [ha, beq_self_eq_true, if_true]
        refine ⟨hs, ?_⟩
        rw [hv, Finset.sum_range_succ, ha]; simp
      · simp only [beq_iff_eq, ha, if_false]
        have inner := fold_invariant (fun m (acc' : Array Int) => acc'.size = sizeL dr.toList ∧
            evalA dr.toList acc' z = evalA dr.toList acc z + ∑ k₂ ∈ range m,
              (p.get k₁ : ℝ) * monoL dp.toList k₁ z * ((q.get k₂ : ℝ) * monoL dq.toList k₂ z))
          (size dq) (fun k₂ _ acc' => mulInner q dp dq dr k₁ (p.get k₁) k₂ acc') acc ⟨hs, by simp⟩
          fun k₂ hk₂ acc' ⟨hs', hv'⟩ => by
            simp only [mulInner]
            by_cases hb : q.get k₂ = 0
            · simp only [hb, beq_self_eq_true, if_true]
              refine ⟨hs', ?_⟩
              rw [hv', Finset.sum_range_succ, hb]; simp
            · simp only [beq_iff_eq, hb, if_false]
              have hrm := remapL_mul dr.toList _ _ hdom k₁ k₂ hk₁ hk₂ z
              rw [remap_getElem! _ _ _ hk₁, remap_getElem! _ _ _ hk₂]
              refine ⟨by simp [hs'], ?_⟩
              rw [evalA_modify_add _ _ _ _ z hs' hrm.1, hv', hrm.2, Finset.sum_range_succ]
              push_cast; ring
        refine ⟨inner.1, ?_⟩
        rw [inner.2, hv, Finset.sum_range_succ, Finset.mul_sum]
        rfl
  rw [key.2]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, Finset.mul_sum]; rfl

@[simp] theorem eval_mul (p q : Poly) (z : ℕ → ℝ) : (mul p q).eval z = p.eval z * q.eval z := by
  have h := mul_coef_eval p q _ _ _ (dom3_mul p q) z
  have h' : evalA (mul p q).degs.toList (mul p q).coef z =
      evalA p.degs.toList p.coef z * evalA q.degs.toList q.coef z := by
    rw [← evalA_pad p.degs (max p.degs.size q.degs.size),
      ← evalA_pad q.degs (max p.degs.size q.degs.size)]
    exact h
  rw [eval_eq, eval_eq, eval_eq, h']
  simp only [mul, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  ring

@[simp] theorem eval_mul' (p q : Poly) (z : ℕ → ℝ) : (p * q).eval z = p.eval z * q.eval z :=
  eval_mul p q z

/-! ### Monomials and variables -/

theorem evalA_last (ds : List ℕ) (v : Int) (z : ℕ → ℝ) :
    evalA ds ((Array.replicate (sizeL ds - 1) 0).push v) z = v * prodL ds z := by
  have hS := sizeL_pos ds
  rw [evalA, ← monoL_last]
  rw [← evalL_single ds (sizeL ds - 1) _ z (by omega)]
  refine evalL_congr ds 0 (fun k hk => ?_) z
  rw [Nat.zero_add, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_replicate]
  by_cases h1 : k = sizeL ds - 1
  · simp [h1]
  · simp [h1, Array.getElem?_replicate, show k < sizeL ds - 1 by omega]

@[simp] theorem eval_mono (e : Array ℕ) (c : Dy) (z : ℕ → ℝ) :
    (mono e c).eval z = c.val * prodL e.toList z := by
  rw [eval_eq]; simp only [mono]
  rw [show size e = sizeL e.toList from rfl, evalA_last, Dy.val]; ring

theorem prodL_var (i : ℕ) (z : ℕ → ℝ) : prodL (List.replicate i 0 ++ [1]) z = z i := by
  induction i generalizing z with
  | zero => simp [prodL]
  | succ i ih => simp [List.replicate_succ, prodL, ih]

@[simp] theorem eval_var (i : ℕ) (z : ℕ → ℝ) : (var i).eval z = z i := by
  simp [var, prodL_var, Dy.val]

@[simp] theorem eval_mulMono (p : Poly) (e : Array ℕ) (c : Dy) (z : ℕ → ℝ) :
    (mulMono p e c).eval z = p.eval z * (c.val * prodL e.toList z) := by
  simp [mulMono]

end Poly

end Nieuwland.HigherDimensions.Arith

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

namespace Poly

/-- The coefficients as real numbers. -/
noncomputable def coefR (p : Poly) : ℕ → ℝ := fun k => (p.get k : ℝ)

/-- The variables before `i` (after padding to reach `i`). -/
def preL (p : Poly) (i : ℕ) : List ℕ := (pad p.degs (i + 1)).toList.take i

/-- The variables after `i`. -/
def postL (p : Poly) (i : ℕ) : List ℕ := (pad p.degs (i + 1)).toList.drop (i + 1)

theorem length_pad_toList (p : Poly) (i : ℕ) : i < (pad p.degs (i + 1)).toList.length := by
  rw [Array.length_toList, size_pad]; omega

theorem preL_length (p : Poly) (i : ℕ) : (preL p i).length = i := by
  have := length_pad_toList p i
  simp only [preL, List.length_take]; omega

theorem deg_pad (degs : Array ℕ) (n i : ℕ) : deg (pad degs n) i = deg degs i := by
  unfold deg pad; split_ifs with h
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
    split_ifs <;> simp_all <;> omega
  · rfl

theorem pad_split (p : Poly) (i : ℕ) :
    (pad p.degs (i + 1)).toList = preL p i ++ deg p.degs i :: postL p i := by
  have h := length_pad_toList p i
  unfold preL postL
  conv_lhs => rw [← List.take_append_drop i (pad p.degs (i + 1)).toList]
  rw [← List.getElem_cons_drop h, getElem_pad_toList]
  rfl

theorem eval_fibre (p : Poly) (i : ℕ) (z : ℕ → ℝ) :
    p.eval z = 2 ^ p.exp * fibre (preL p i) (postL p i) (deg p.degs i) p.coefR z
      (fun j => z i ^ j) := by
  rw [eval_eq, ← evalA_pad p.degs (i + 1), evalA, pad_split, evalL_split, preL_length]
  rfl

theorem eval_update_fibre (p : Poly) (i : ℕ) (z : ℕ → ℝ) (t : ℝ) :
    p.eval (Function.update z i t) = 2 ^ p.exp * fibre (preL p i) (postL p i) (deg p.degs i)
      p.coefR z (fun j => t ^ j) := by
  rw [eval_fibre p i]
  have := fibre_update (preL p i) (postL p i) (deg p.degs i) p.coefR z t (fun j => t ^ j)
  rw [preL_length] at this
  simp only [Function.update_self]
  rw [this]

theorem toList_set! (a : Array ℕ) (i v : ℕ) : (a.set! i v).toList = a.toList.set i v := by
  simp [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

/-- The kernel: a matrix in variable `i` changes the weights of the powers of `z_i`. -/
theorem eval_fibreMap (p : Poly) (i d' : ℕ) (W : Array (Array Int)) (wexp : Int) (z : ℕ → ℝ) :
    (fibreMap p i d' W wexp).eval z = 2 ^ p.exp * fibre (preL p i) (postL p i) (deg p.degs i)
      p.coefR z (fun j => 2 ^ wexp *
        ∑ k ∈ range (d' + 1), z i ^ k * ((W.getD k #[]).getD j 0 : ℝ)) := by
  have hset : ((pad p.degs (i + 1)).set! i d').toList = preL p i ++ d' :: postL p i := by
    rw [toList_set!, pad_split, List.set_append, preL_length]; simp
  rw [eval_eq]
  simp only [fibreMap, addMul_eq]
  rw [hset, evalA, evalL_split, preL_length, zpow_add₀ two_ne_zero, mul_assoc,
    ← fibre_smul]
  congr 1
  rw [fibre_map (preL p i) (postL p i) (deg p.degs i) d' p.coefR _
    (fun k j => ((W.getD k #[]).getD j 0 : ℝ))]
  · exact fibre_congr _ _ _ _ _ fun j _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  · intro a ha k hk r hr
    rw [show inner (pad p.degs (i + 1)) i = sizeL (p.postL i) from rfl,
      show outer (pad p.degs (i + 1)) i = sizeL (p.preL i) from rfl,
      build3_getD _ _ _ _ a k r ha (by omega) hr, fold_add_sum]
    simp only [deg_pad, coefR]
    push_cast
    rfl

/-! ### Shifts -/

theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  refine fold_invariant (fun m acc => acc = n.choose m) k _ 1 (by simp) fun m _ acc h => ?_
  rw [h, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

theorem getD_getD_ofFn (m n : ℕ) (f : Fin m → Fin n → Int) (k j : ℕ) (hk : k < m)
    (hj : j < n) :
    ((Array.ofFn fun k => Array.ofFn fun j => f k j).getD k #[]).getD j 0 = f ⟨k, hk⟩ ⟨j, hj⟩ := by
  simp [Array.getD_eq_getD_getElem?, hk, hj]

theorem taylor_weight (c h : Dy) (d j k : ℕ) (hj : j ≤ d) (hk : k ≤ d) :
    (2 : ℝ) ^ (taylor c h d).2 * (((taylor c h d).1.getD k #[]).getD j 0 : ℝ) =
      if k ≤ j then (j.choose k : ℝ) * c.val ^ (j - k) * h.val ^ k else 0 := by
  simp only [taylor]
  rw [getD_getD_ofFn _ _ _ k j (by omega) (by omega)]
  dsimp only
  split_ifs with hkj
  · set m : Int := min (min c.exp h.exp) 0
    have hm1 : m ≤ c.exp := by omega
    have hm2 : m ≤ h.exp := by omega
    have hm0 : m ≤ 0 := by omega
    have hjk : ((j - k : ℕ) : Int) = j - k := by omega
    have hnn : 0 ≤ c.exp * ((j - k : ℕ) : Int) + h.exp * (k : Int) - (d : Int) * m := by
      rw [hjk]; nlinarith
    rw [Int.shiftLeft_eq, binom_eq_choose]
    push_cast
    rw [show ((2 : ℝ) ^ (c.exp * ((j - k : ℕ) : Int) + h.exp * (k : Int) - (d : Int) * m).toNat) =
      2 ^ (c.exp * ((j - k : ℕ) : Int) + h.exp * (k : Int) - (d : Int) * m) by
        rw [← zpow_natCast]; congr 1; omega]
    simp only [Dy.val, mul_pow]
    rw [← zpow_natCast (2 ^ c.exp), ← zpow_natCast (2 ^ h.exp), ← zpow_mul, ← zpow_mul]
    have e2 : (2 : ℝ) ^ ((d : Int) * m) * 2 ^ (c.exp * ((j - k : ℕ) : Int) + h.exp * (k : Int) -
        (d : Int) * m) = 2 ^ (c.exp * ((j - k : ℕ) : Int)) * 2 ^ (h.exp * (k : Int)) := by
      rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; ring
    calc _ = (j.choose k : ℝ) * (c.man : ℝ) ^ (j - k) * (h.man : ℝ) ^ k *
          (2 ^ ((d : Int) * m) * 2 ^ (c.exp * ((j - k : ℕ) : Int) + h.exp * (k : Int) -
            (d : Int) * m)) := by ring
      _ = _ := by rw [e2]; ring
  · simp

theorem eval_shiftVar (p : Poly) (i : ℕ) (c h : Dy) (z : ℕ → ℝ) :
    (shiftVar p i c h).eval z = p.eval (Function.update z i (c.val + h.val * z i)) := by
  rw [eval_update_fibre]
  simp only [shiftVar]
  rw [eval_fibreMap]
  congr 1
  refine fibre_congr _ _ _ _ _ fun j hj => ?_
  set d := deg p.degs i
  calc (2 : ℝ) ^ (taylor c h d).2 * ∑ k ∈ range (d + 1),
        z i ^ k * (((taylor c h d).1.getD k #[]).getD j 0 : ℝ)
      = ∑ k ∈ range (d + 1), z i ^ k *
          (if k ≤ j then (j.choose k : ℝ) * c.val ^ (j - k) * h.val ^ k else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← taylor_weight c h d j k hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    _ = ∑ k ∈ range (j + 1), z i ^ k *
          (if k ≤ j then (j.choose k : ℝ) * c.val ^ (j - k) * h.val ^ k else 0) :=
        (Finset.sum_subset (fun x hx => by simp at hx ⊢; omega) fun k _ hk => by
          simp at hk; simp [show ¬ k ≤ j by omega]).symm
    _ = (c.val + h.val * z i) ^ j := by
        rw [add_comm c.val, add_pow]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (by simp at hk; omega)]; ring

theorem eval_halfShift (p : Poly) (i : ℕ) (up : Bool) (z : ℕ → ℝ) :
    (halfShift p i up).eval z =
      p.eval (Function.update z i (((if up then 1 else -1) + z i) / 2)) := by
  rw [halfShift, eval_shiftVar]
  congr 2
  cases up <;> simp [Dy.val] <;> ring

theorem eval_shiftAll (p : Poly) (cs hs : Array Dy) (z : ℕ → ℝ) :
    (shiftAll p cs hs).eval z = p.eval fun i =>
      if i < cs.size then (cs.getD i ⟨0, 0⟩).val + (hs.getD i ⟨1, 0⟩).val * z i else z i := by
  unfold shiftAll
  have key := fold_invariant (fun m (acc : Poly) => m ≤ cs.size ∧ ∀ z, acc.eval z =
      p.eval fun i =>
        if i < m then (cs.getD i ⟨0, 0⟩).val + (hs.getD i ⟨1, 0⟩).val * z i else z i) cs.size
    (fun i h acc => shiftVar acc i cs[i] (hs.getD i ⟨1, 0⟩)) p ⟨by omega, fun z => by simp⟩
    fun m hm acc ⟨_, h⟩ => ⟨by omega, fun z => by
      rw [eval_shiftVar, h]
      congr 1
      funext t
      by_cases htm : t = m
      · subst htm
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm]
      · by_cases ht : t < m
        · simp [Function.update_of_ne htm, ht, show t < m + 1 by omega]
        · simp [Function.update_of_ne htm, ht, show ¬ t < m + 1 by omega]⟩
  exact key.2 z

/-! ### Division by a power of one variable -/

theorem weight_dropBelow (d k j : ℕ) (hj : j ≤ d) (x : ℝ) :
    2 ^ (0 : Int) * ∑ k' ∈ range (d - k + 1), x ^ k' * ((((Array.ofFn (n := d - k + 1) fun k' =>
      Array.ofFn (n := d + 1) fun j : Fin (d + 1) => if j.1 = k'.1 + k then (1 : Int) else 0).getD
        k' #[]).getD j 0 : Int) : ℝ) = if k ≤ j then x ^ (j - k) else 0 := by
  rw [zpow_zero, one_mul]
  trans ∑ k' ∈ range (d - k + 1), if k' + k = j then x ^ k' else 0
  · refine Finset.sum_congr rfl fun k' hk' => ?_
    rw [getD_getD_ofFn _ _ _ k' j (by simpa using hk') (by omega)]
    dsimp only
    split_ifs with h1 h2 h2 <;> first | omega | simp
  · split_ifs with hkj
    · rw [Finset.sum_eq_single (j - k)]
      · simp [show j - k + k = j by omega]
      · intro b _ hb; simp [show b + k ≠ j by omega]
      · intro h; simp at h; omega
    · exact Finset.sum_eq_zero fun k' _ => by simp [show k' + k ≠ j by omega]

theorem weight_truncBelow (d k j : ℕ) (hj : j ≤ d) (x : ℝ) :
    2 ^ (0 : Int) * ∑ k' ∈ range (d + 1), x ^ k' * ((((Array.ofFn (n := d + 1) fun k' =>
      Array.ofFn (n := d + 1) fun j : Fin (d + 1) =>
        if j.1 = k'.1 ∧ j.1 < k then (1 : Int) else 0).getD k' #[]).getD j 0 : Int) : ℝ) =
      if j < k then x ^ j else 0 := by
  rw [zpow_zero, one_mul]
  trans ∑ k' ∈ range (d + 1), if k' = j ∧ j < k then x ^ k' else 0
  · refine Finset.sum_congr rfl fun k' hk' => ?_
    rw [getD_getD_ofFn _ _ _ k' j (by simpa using hk') (by omega)]
    dsimp only
    split_ifs with h1 h2 h2 <;> first | omega | simp
  · split_ifs with hjk
    · rw [Finset.sum_eq_single j]
      · simp [hjk]
      · intro b _ hb; simp [hb]
      · intro h; simp at h; omega
    · exact Finset.sum_eq_zero fun k' _ => by simp [hjk]

theorem eval_dropBelow_fibre (p : Poly) (i k : ℕ) (z : ℕ → ℝ) :
    (dropBelow p i k).eval z = 2 ^ p.exp * fibre (preL p i) (postL p i) (deg p.degs i) p.coefR z
      (fun j => if k ≤ j then z i ^ (j - k) else 0) := by
  simp only [dropBelow]
  rw [eval_fibreMap]
  congr 1
  exact fibre_congr _ _ _ _ _ fun j hj => weight_dropBelow _ k j hj (z i)

theorem eval_truncBelow_fibre (p : Poly) (i k : ℕ) (z : ℕ → ℝ) :
    (truncBelow p i k).eval z = 2 ^ p.exp * fibre (preL p i) (postL p i) (deg p.degs i) p.coefR z
      (fun j => if j < k then z i ^ j else 0) := by
  simp only [truncBelow]
  rw [eval_fibreMap]
  congr 1
  exact fibre_congr _ _ _ _ _ fun j hj => weight_truncBelow _ k j hj (z i)

/-- Always: `p = z_i^k * dropBelow p i k + truncBelow p i k`. -/
theorem eval_split_dropBelow (p : Poly) (i k : ℕ) (z : ℕ → ℝ) :
    p.eval z = z i ^ k * (dropBelow p i k).eval z + (truncBelow p i k).eval z := by
  rw [eval_dropBelow_fibre, eval_truncBelow_fibre, eval_fibre p i]
  conv_rhs => rw [mul_left_comm, ← mul_add, ← fibre_smul, ← fibre_add]
  congr 1
  refine fibre_congr _ _ _ _ _ fun j _ => ?_
  split_ifs with h1 h2 h2
  · omega
  · rw [add_zero, ← pow_add]; congr 1; omega
  · simp
  · omega

theorem lowZero_iff (p : Poly) (i k : ℕ) : lowZero p i k = true ↔
    ∀ a < sizeL (preL p i), ∀ j < min k (deg p.degs i + 1), ∀ r < sizeL (postL p i),
      p.get ((a * (deg p.degs i + 1) + j) * sizeL (postL p i) + r) = 0 := by
  simp only [lowZero, nat_all_iff, beq_iff_eq, deg_pad]
  rfl

/-- Exact division: `lowZero p i k` gives `p = z_i^k * dropBelow p i k`. -/
theorem eval_dropBelow (p : Poly) (i k : ℕ) (h : lowZero p i k = true) (z : ℕ → ℝ) :
    p.eval z = z i ^ k * (dropBelow p i k).eval z := by
  rw [eval_split_dropBelow p i k z, eval_truncBelow_fibre]
  have h0 : fibre (preL p i) (postL p i) (deg p.degs i) p.coefR z
      (fun j => if j < k then z i ^ j else 0) = 0 := by
    unfold fibre
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.sum_eq_zero fun j hj => ?_, mul_zero]
    dsimp only
    split_ifs with hjk
    · rw [evalL_flat, Finset.sum_eq_zero fun r hr => ?_, mul_zero]
      simp only [coefR, Nat.zero_add]
      rw [(lowZero_iff p i k).mp h a (by simpa using ha) j (by simp at hj; omega) r
        (by simpa using hr)]
      simp
    · simp
  rw [h0, mul_zero, add_zero]

end Poly

end Nieuwland.HigherDimensions.Arith

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

namespace Poly

/-! ### Linear combinations -/

theorem size_join (a b : Array ℕ) : (join a b).size = max a.size b.size := by simp [join]

theorem linDegs_le (ts : Array (Dy × Poly)) (t : ℕ) (ht : t < ts.size) :
    ts[t].2.degs.size ≤ (linDegs ts).size ∧ ∀ i, deg ts[t].2.degs i ≤ deg (linDegs ts) i := by
  have key := fold_invariant (fun m (acc : Array ℕ) => ∀ t (ht : t < ts.size), t < m →
      ts[t].2.degs.size ≤ acc.size ∧ ∀ i, deg ts[t].2.degs i ≤ deg acc i) ts.size
    (fun t h acc => join acc ts[t].2.degs) #[] (fun _ _ h => absurd h (Nat.not_lt_zero _))
    fun m hm acc h t ht htm => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp htm with htm | rfl
      · obtain ⟨h1, h2⟩ := h t ht htm
        exact ⟨by rw [size_join]; omega, fun i => (h2 i).trans (deg_join_left _ _ i)⟩
      · exact ⟨by rw [size_join]; omega, fun i => deg_join_right _ _ i⟩
  exact key t ht ht

theorem linExp_le (ts : Array (Dy × Poly)) (t : ℕ) (ht : t < ts.size) (hc : ts[t].1.man ≠ 0) :
    linExp ts ≤ ts[t].1.exp + ts[t].2.exp := by
  have key := fold_invariant (fun m (acc : Option Int) => ∀ t (ht : t < ts.size), t < m →
      ts[t].1.man ≠ 0 → ∃ a, acc = some a ∧ a ≤ ts[t].1.exp + ts[t].2.exp) ts.size
    (fun t _ (acc : Option Int) =>
      if ts[t].1.man = 0 then acc else
      some (min (acc.getD (ts[t].1.exp + ts[t].2.exp)) (ts[t].1.exp + ts[t].2.exp))) none
    (fun _ _ h => absurd h (Nat.not_lt_zero _))
    fun m hm acc h t ht htm hc => by
      by_cases h0 : ts[m].1.man = 0
      · rw [if_pos h0]
        rcases Nat.lt_succ_iff_lt_or_eq.mp htm with htm | rfl
        · exact h t ht htm hc
        · exact absurd h0 hc
      · rw [if_neg h0]
        rcases Nat.lt_succ_iff_lt_or_eq.mp htm with htm | rfl
        · obtain ⟨a, ha, hle⟩ := h t ht htm hc
          subst ha
          exact ⟨_, rfl, (min_le_left _ _).trans hle⟩
        · exact ⟨_, rfl, min_le_right _ _⟩
  obtain ⟨a, ha, hle⟩ := key t ht ht hc
  unfold linExp
  rw [ha]
  exact hle

/-- One term of `lin`. -/
theorem linAdd_spec (degs : Array ℕ) (e : Int) (out : Array Int) (c : Dy) (p : Poly)
    (z : ℕ → ℝ) (hs : out.size = size degs) (hn : p.degs.size ≤ degs.size)
    (hd : ∀ i, deg p.degs i ≤ deg degs i) (he : c.man ≠ 0 → e ≤ c.exp + p.exp) :
    (linAdd degs e out c p).size = size degs ∧
      2 ^ e * evalA degs.toList (linAdd degs e out c p) z =
        2 ^ e * evalA degs.toList out z + c.val * p.eval z := by
  unfold linAdd
  by_cases h0 : c.man = 0
  · rw [if_pos h0]
    exact ⟨hs, by simp [Dy.val, h0]⟩
  rw [if_neg h0]
  have he' := he h0
  simp only [mulZ_eq]
  set m := c.man * pow2 (c.exp + p.exp - e).toNat
  have hm : (2 : ℝ) ^ e * (m : ℝ) = c.val * 2 ^ p.exp := by
    simp only [m, pow2_eq, Dy.val]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero, mul_assoc,
      ← zpow_add₀ two_ne_zero]
    congr 2
    omega
  have hsum : ∀ (idx : ℕ → ℕ) (n : ℕ),
      2 ^ e * (evalA degs.toList out z + ∑ k ∈ range n, ((m * p.get k : Int) : ℝ) *
        monoL degs.toList (idx k) z) =
      2 ^ e * evalA degs.toList out z +
        c.val * (2 ^ p.exp * ∑ k ∈ range n, (p.get k : ℝ) * monoL degs.toList (idx k) z) := by
    intro idx n
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    calc (2 : ℝ) ^ e * ((m : ℝ) * (p.get k : ℝ) * monoL degs.toList (idx k) z)
        = (2 ^ e * (m : ℝ)) * ((p.get k : ℝ) * monoL degs.toList (idx k) z) := by ring
      _ = _ := by rw [hm]; ring
  split_ifs with hdeg
  · have hdeg' : p.degs = degs := by simpa using hdeg
    have := evalA_scatter degs.toList out (size degs) (fun k => k) (fun k => m * p.get k) z hs
      fun k hk => hk
    refine ⟨this.1, ?_⟩
    rw [this.2, hsum, eval_eq, hdeg', evalA_flat degs.toList p.coef]
    rfl
  · set fl := pad p.degs degs.size
    have hfl : fl.toList.length = degs.size := by simp [fl, size_pad]; omega
    have hdom : Dom3 fl.toList (List.replicate degs.size 0) degs.toList :=
      dom3_of_getElem _ _ _ (by rw [hfl]; rfl) (by simp) fun i hi => by
        have hi' : i < degs.size := by simpa using hi
        rw [getElem_pad_toList, List.getElem_replicate, Nat.add_zero, Array.getElem_toList]
        have := hd i
        simp only [deg, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi',
          Option.getD_some] at this
        rw [Array.getD_eq_getD_getElem?]; exact this
    have hmono : ∀ k < sizeL fl.toList, remapL fl.toList degs.toList k < sizeL degs.toList ∧
        monoL degs.toList (remapL fl.toList degs.toList k) z = monoL fl.toList k z := by
      intro k hk
      have := remapL_mul degs.toList _ _ hdom k 0 hk (by simp [sizeL_replicate_zero]) z
      rw [remapL_zero, Nat.add_zero, monoL_zero, mul_one] at this
      exact this
    have := evalA_scatter degs.toList out (size fl) (fun k => (remap fl degs)[k]!)
      (fun k => m * p.get k) z hs fun k hk => by
        rw [remap_getElem! _ _ _ hk]; exact (hmono k hk).1
    refine ⟨this.1, ?_⟩
    rw [this.2, hsum, eval_eq, ← evalA_pad p.degs degs.size,
      evalA_flat (pad p.degs degs.size).toList p.coef]
    congr 3
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < sizeL fl.toList := Finset.mem_range.mp hk
    rw [remap_getElem! _ _ _ hk', (hmono k hk').2]
    rfl

/-- `lin` is the linear combination. -/
theorem eval_lin (ts : Array (Dy × Poly)) (z : ℕ → ℝ) :
    (lin ts).eval z = ∑ t : Fin ts.size, ts[t].1.val * ts[t].2.eval z := by
  set degs := linDegs ts
  set e := linExp ts
  have key := fold_invariant (fun m (out : Array Int) => out.size = size degs ∧
      2 ^ e * evalA degs.toList out z = ∑ t ∈ range m,
        (ts.getD t default).1.val * (ts.getD t default).2.eval z) ts.size
    (fun t h out => linAdd degs e out ts[t].1 ts[t].2) (Array.replicate (size degs) 0)
    ⟨by simp, by simp [evalA_replicate_zero]⟩
    fun t ht out ⟨h1, h2⟩ => by
      obtain ⟨hn, hd⟩ := linDegs_le ts t ht
      have := linAdd_spec degs e out ts[t].1 ts[t].2 z h1 hn hd (linExp_le ts t ht)
      refine ⟨this.1, ?_⟩
      rw [this.2, h2, Finset.sum_range_succ]
      simp [Array.getD_eq_getD_getElem?, ht]
  rw [eval_eq]
  refine key.2.trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Array.getD_eq_getD_getElem?]

end Poly

end Nieuwland.HigherDimensions.Arith
