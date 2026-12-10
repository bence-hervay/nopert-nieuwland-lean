import HigherDimensions.Modules.Arith.PolyLemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Division by a power of one variable, from a semantic identity

If `p = z_i^k * f` as functions, with `f` continuous in `z_i`, then `dropBelow p i k = f`: the low
part `truncBelow p i k` (degree `< k` in `z_i`) is `z_i^k * (f - dropBelow p i k)`, and a polynomial
of degree `< k` divisible by `t^k` with a continuous quotient vanishes
(`coeff_eq_zero_of_eq_pow_mul`).
-/

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

/-- A polynomial `Σ_{j<k} a_j t^j` equal to `t^k * h t` with `h` continuous is zero. -/
theorem coeff_eq_zero_of_eq_pow_mul : ∀ (k : ℕ) (a : ℕ → ℝ) (h : ℝ → ℝ), Continuous h →
    (∀ t, ∑ j ∈ range k, a j * t ^ j = t ^ k * h t) → ∀ j < k, a j = 0
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, a, h, hc, he, j, hj => by
    have h0 : a 0 = 0 := by
      have := he 0
      rw [Finset.sum_range_succ'] at this
      simpa using this
    have hs : ∀ t, ∑ j ∈ range k, a (j + 1) * t ^ j = t ^ k * h t := by
      have hcont : Continuous fun t => ∑ j ∈ range k, a (j + 1) * t ^ j := by fun_prop
      have hcont' : Continuous fun t => t ^ k * h t := by fun_prop
      have heq : Set.EqOn (fun t => ∑ j ∈ range k, a (j + 1) * t ^ j) (fun t => t ^ k * h t)
          {0}ᶜ := by
        intro t ht
        have ht : t ≠ 0 := ht
        have := he t
        rw [Finset.sum_range_succ', h0, zero_mul, add_zero, pow_succ] at this
        have e : t * ∑ j ∈ range k, a (j + 1) * t ^ j = t * (t ^ k * h t) := by
          rw [Finset.mul_sum, show t * (t ^ k * h t) = t ^ k * t * h t by ring, ← this]
          exact Finset.sum_congr rfl fun j _ => by ring
        exact mul_left_cancel₀ ht e
      exact congrFun (Continuous.ext_on (dense_compl_singleton 0) hcont hcont' heq)
    rcases j with _ | j
    · exact h0
    · exact coeff_eq_zero_of_eq_pow_mul k (fun j => a (j + 1)) h hc hs j (by omega)

namespace Poly

theorem fibre_update' (p : Poly) (i : ℕ) (z : ℕ → ℝ) (t : ℝ) (φ : ℕ → ℝ) :
    fibre (preL p i) (postL p i) (deg p.degs i) p.coefR (Function.update z i t) φ =
      fibre (preL p i) (postL p i) (deg p.degs i) p.coefR z φ := by
  have := fibre_update (preL p i) (postL p i) (deg p.degs i) p.coefR z t φ
  rwa [preL_length] at this

theorem mul_add_div' (a S r : ℕ) (hr : r < S) : (a * S + r) / S = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem mul_add_mod' (a S r : ℕ) (hr : r < S) : (a * S + r) % S = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem fibre_eq_sum (pre post : List ℕ) (d : ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) (φ : ℕ → ℝ) :
    fibre pre post d c z φ = ∑ j ∈ range (d + 1), φ j * ∑ a ∈ range (sizeL pre),
      monoL pre a z * evalL post c ((a * (d + 1) + j) * sizeL post)
        (fun t => z (t + pre.length + 1)) := by
  unfold fibre
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

/-- Division of a polynomial that is `z_i^k * f` as a function, `f` continuous in `z_i`.

Proof steps:
* The low part, as a polynomial in `t = z_i`
* `T = t^k (f - D)` on the line through `z`
* Hence `f = D` off `z_i = 0`, and everywhere by continuity -/
theorem eval_dropBelow_of_eq (p : Poly) (i k : ℕ) (f : (ℕ → ℝ) → ℝ)
    (hf : ∀ z, p.eval z = z i ^ k * f z)
    (hc : ∀ z, Continuous fun t => f (Function.update z i t)) (z : ℕ → ℝ) :
    (dropBelow p i k).eval z = f z := by
  set pre := preL p i
  set post := postL p i
  set d := deg p.degs i
  set G : ℕ → ℝ := fun j => 2 ^ p.exp * ∑ a ∈ range (sizeL pre), monoL pre a z *
    evalL post p.coefR ((a * (d + 1) + j) * sizeL post) (fun t => z (t + pre.length + 1))
  have hT : ∀ t, (truncBelow p i k).eval (Function.update z i t) =
      ∑ j ∈ range (d + 1), (if j < k then t ^ j else 0) * G j := by
    intro t
    rw [eval_truncBelow_fibre]
    simp only [Function.update_self]
    rw [fibre_update' p i, fibre_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [G]; ring
  have hD : ∀ t, (dropBelow p i k).eval (Function.update z i t) =
      ∑ j ∈ range (d + 1), (if k ≤ j then t ^ (j - k) else 0) * G j := by
    intro t
    rw [eval_dropBelow_fibre]
    simp only [Function.update_self]
    rw [fibre_update' p i, fibre_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [G]; ring
  have hline : ∀ t, ∑ j ∈ range k, (if j < d + 1 then G j else 0) * t ^ j =
      t ^ k * (f (Function.update z i t) - (dropBelow p i k).eval (Function.update z i t)) := by
    intro t
    have hs := eval_split_dropBelow p i k (Function.update z i t)
    rw [hf, Function.update_self] at hs
    have e : ∑ j ∈ range k, (if j < d + 1 then G j else 0) * t ^ j =
        ∑ j ∈ range (d + 1), (if j < k then t ^ j else 0) * G j := by
      simp only [ite_mul, zero_mul, mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have : (range k).filter (· < d + 1) = (range (d + 1)).filter (· < k) := by
        ext j; simp; omega
      rw [this]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, ← hT t, mul_sub]; linarith
  have hcD : Continuous fun t => (dropBelow p i k).eval (Function.update z i t) := by
    simp only [hD]
    refine continuous_finset_sum _ fun j _ => Continuous.mul ?_ continuous_const
    split_ifs
    · fun_prop
    · exact continuous_const
  have hzero := coeff_eq_zero_of_eq_pow_mul k _ _ ((hc z).sub hcD) hline
  have hoff : Set.EqOn (fun t => f (Function.update z i t))
      (fun t => (dropBelow p i k).eval (Function.update z i t)) {0}ᶜ := by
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
  simpa using this.symm

end Poly

end Nieuwland.HigherDimensions.Arith

namespace Nieuwland.HigherDimensions.Arith

open Finset Layout

/-- The identity theorem: a dense polynomial that vanishes everywhere has zero coefficients. -/
theorem evalL_coeff_eq_zero : ∀ (ds : List ℕ) (c : ℕ → ℝ) (off : ℕ),
    (∀ z, evalL ds c off z = 0) → ∀ m < sizeL ds, c (off + m) = 0
  | [], c, off, h, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simpa [evalL] using h fun _ => 0
  | d :: ds, c, off, h, m, hm => by
    have hS := sizeL_pos ds
    have hG : ∀ j < d + 1, ∀ z', evalL ds c (off + j * sizeL ds) z' = 0 := by
      intro j hj z'
      refine coeff_eq_zero_of_eq_pow_mul (d + 1)
        (fun j => evalL ds c (off + j * sizeL ds) z') (fun _ => 0) continuous_const
        (fun t => ?_) j hj
      have := h fun i => if i = 0 then t else z' (i - 1)
      simp only [evalL] at this
      rw [mul_zero, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [if_true, mul_comm]
      congr 2
    have hmq : m / sizeL ds < d + 1 := by
      rw [sizeL_cons] at hm; exact (Nat.div_lt_iff_lt_mul hS).mpr hm
    have := evalL_coeff_eq_zero ds c (off + m / sizeL ds * sizeL ds) (hG _ hmq) (m % sizeL ds)
      (Nat.mod_lt _ hS)
    rwa [Nat.add_assoc, Nat.div_add_mod'] at this

namespace Poly

/-- The identity theorem on the hyperplane `z_i = 0`: a polynomial vanishing there has no terms of
degree 0 in `z_i`.

Proof steps:
* The coefficients of degree 0 in `z_i`, as a polynomial in the layout `pre ++ 0 :: post` -/
theorem lowZero_of_eval_eq_zero (p : Poly) (i : ℕ) (h : ∀ y, y i = 0 → p.eval y = 0) :
    p.lowZero i 1 = true := by
  set pre := preL p i
  set post := postL p i
  set d := deg p.degs i
  set S := sizeL post
  set c' : ℕ → ℝ := fun m => p.coefR ((m / S) * (d + 1) * S + m % S)
  have hS : 0 < S := sizeL_pos _
  have hblock : ∀ (a : ℕ) (w : ℕ → ℝ), evalL post c' (a * S) w = evalL post p.coefR
      ((a * (d + 1) + 0) * S) w := by
    intro a w
    rw [evalL_flat, evalL_flat]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    congr 1
    simp only [c']
    rw [mul_add_div' a S r hr', mul_add_mod' a S r hr']
    congr 1
  have hzero : ∀ y, evalL (pre ++ 0 :: post) c' 0 y = 0 := by
    intro y
    have hy := h (Function.update y i 0) (by simp)
    rw [eval_update_fibre, fibre_eq_sum] at hy
    rw [evalL_split, fibre_eq_sum]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hy ⊢
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by simp] at hy
    simp only [pow_zero, one_mul, zero_add] at hy
    rcases mul_eq_zero.mp hy with h2 | h2
    · exact absurd h2 (zpow_ne_zero _ two_ne_zero)
    · rw [← h2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.mul_one, hblock]
      simp only [Nat.add_zero]
      rfl
  rw [lowZero_iff]
  intro a ha j hj r hr
  have hj0 : j = 0 := by omega
  subst hj0
  have hr' : r < S := hr
  have := evalL_coeff_eq_zero (pre ++ 0 :: post) c' 0 hzero (a * S + r) (by
    rw [sizeL_append, sizeL_cons]
    calc a * S + r < a * S + S := by omega
      _ = (a + 1) * S := by ring
      _ ≤ sizeL pre * ((0 + 1) * S) := by
        rw [Nat.zero_add, Nat.one_mul]; exact Nat.mul_le_mul_right _ ha)
  simp only [c', Nat.zero_add, coefR] at this
  have key : (a * S + r) / S * (d + 1) * S + (a * S + r) % S = (a * (d + 1) + 0) * S + r := by
    rw [mul_add_div' a S r hr', mul_add_mod' a S r hr']; ring
  rw [key] at this
  exact_mod_cast this

/-- Division by one power of `z_i` once the hyperplane test passed. -/
theorem eval_dropBelow_one (p : Poly) (i : ℕ) (h : p.lowZero i 1 = true) (y : ℕ → ℝ) :
    p.eval y = y i * (p.dropBelow i 1).eval y := by
  rw [eval_dropBelow p i 1 h, pow_one]

end Poly

end Nieuwland.HigherDimensions.Arith

namespace Nieuwland.HigherDimensions.Arith

namespace Poly

open Finset Layout

/-- The hyperplane test, semantically: `p` has no terms of degree 0 in `z_i` iff it vanishes on
`z_i = 0`. Every operation that keeps vanishing on the hyperplane keeps `lowZero i 1`. -/
theorem lowZero_one_iff (p : Poly) (i : ℕ) :
    p.lowZero i 1 = true ↔ ∀ y, y i = 0 → p.eval y = 0 := by
  refine ⟨fun h y hy => ?_, lowZero_of_eval_eq_zero p i⟩
  rw [eval_dropBelow_one p i h y, hy, zero_mul]

/-! ### Any power of one variable -/

/-- The identity theorem for one slice `z_i^j` of the split at variable `i`: if its polynomial in
the other variables vanishes everywhere, its coefficients are zero.

Proof steps:
* The slice, as a polynomial in the layout `pre ++ 0 :: post` -/
theorem slice_coeff_eq_zero (p : Poly) (i j : ℕ)
    (h : ∀ y, ∑ a ∈ range (sizeL (preL p i)), monoL (preL p i) a y *
      evalL (postL p i) p.coefR ((a * (deg p.degs i + 1) + j) * sizeL (postL p i))
        (fun t => y (t + (preL p i).length + 1)) = 0) :
    ∀ a < sizeL (preL p i), ∀ r < sizeL (postL p i),
      p.get ((a * (deg p.degs i + 1) + j) * sizeL (postL p i) + r) = 0 := by
  set pre := preL p i
  set post := postL p i
  set d := deg p.degs i
  set S := sizeL post
  set c' : ℕ → ℝ := fun m => p.coefR ((m / S) * (d + 1) * S + j * S + m % S)
  have hS : 0 < S := sizeL_pos _
  have hblock : ∀ (a : ℕ) (w : ℕ → ℝ), evalL post c' (a * S) w = evalL post p.coefR
      ((a * (d + 1) + j) * S) w := by
    intro a w
    rw [evalL_flat, evalL_flat]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    congr 1
    simp only [c']
    rw [mul_add_div' a S r hr', mul_add_mod' a S r hr']
    congr 1
    ring
  have hzero : ∀ y, evalL (pre ++ 0 :: post) c' 0 y = 0 := by
    intro y
    rw [evalL_split_off]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (h y)
    simp only [Finset.sum_range_one, pow_zero, one_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
    exact congrArg _ (hblock a _)
  intro a ha r hr
  have hr' : r < S := hr
  have := evalL_coeff_eq_zero (pre ++ 0 :: post) c' 0 hzero (a * S + r) (by
    rw [sizeL_append, sizeL_cons]
    calc a * S + r < a * S + S := by omega
      _ = (a + 1) * S := by ring
      _ ≤ sizeL pre * ((0 + 1) * S) := by
        rw [Nat.zero_add, Nat.one_mul]; exact Nat.mul_le_mul_right _ ha)
  simp only [c', Nat.zero_add, coefR] at this
  have key :
      (a * S + r) / S * (d + 1) * S + j * S + (a * S + r) % S = (a * (d + 1) + j) * S + r := by
    rw [mul_add_div' a S r hr', mul_add_mod' a S r hr']; ring
  rw [key] at this
  exact_mod_cast this

/-- Division by `z_i^k` from a semantic factorisation: if `p = z_i^k * q` as functions for some
polynomial `q`, then `p` has no terms of degree below `k` in `z_i`. -/
theorem lowZero_of_eq_pow_mul (p q : Poly) (i k : ℕ) (h : ∀ y, p.eval y = y i ^ k * q.eval y) :
    p.lowZero i k = true := by
  have hcq : ∀ z, Continuous fun t => q.eval (Function.update z i t) := fun z => by
    simp only [eval_update_fibre q i z, fibre_eq_sum]
    exact continuous_const.mul
      (continuous_finsetSum _ fun j _ => (continuous_pow j).mul continuous_const)
  have hD := eval_dropBelow_of_eq p i k (fun y => q.eval y) h hcq
  have hT : ∀ y, (truncBelow p i k).eval y = 0 := fun y => by
    have := eval_split_dropBelow p i k y
    simp only [h, hD] at this
    linarith
  rw [lowZero_iff]
  intro a ha j hj r hr
  refine slice_coeff_eq_zero p i j (fun y => ?_) a ha r hr
  set d := deg p.degs i
  set G : ℕ → ℝ := fun j => ∑ a ∈ range (sizeL (preL p i)), monoL (preL p i) a y *
    evalL (postL p i) p.coefR ((a * (d + 1) + j) * sizeL (postL p i))
      (fun t => y (t + (preL p i).length + 1))
  have hline : ∀ t, ∑ j' ∈ range k, (if j' < d + 1 then G j' else 0) * t ^ j' =
      t ^ k * (fun _ => (0 : ℝ)) t := by
    intro t
    have hy := hT (Function.update y i t)
    rw [eval_truncBelow_fibre] at hy
    simp only [Function.update_self] at hy
    rw [fibre_update' p i, fibre_eq_sum] at hy
    have h2 : ∑ j ∈ range (d + 1), (if j < k then t ^ j else 0) * G j = 0 := by
      rcases mul_eq_zero.mp hy with h | h
      · exact absurd h (zpow_ne_zero _ two_ne_zero)
      · exact h
    rw [mul_zero]
    refine Eq.trans ?_ h2
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have : (range k).filter (· < d + 1) = (range (d + 1)).filter (· < k) := by
      ext j; simp; omega
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by ring
  have := coeff_eq_zero_of_eq_pow_mul k _ _ continuous_const hline j (by omega)
  simpa [show j < d + 1 by omega] using this

/-- `lowZero` semantically: `p` has no terms of degree below `k` in `z_i` iff `p = z_i^k * q` as
functions for some polynomial `q` (then `q = dropBelow p i k` does). -/
theorem lowZero_iff_exists (p : Poly) (i k : ℕ) :
    p.lowZero i k = true ↔ ∃ q : Poly, ∀ y, p.eval y = y i ^ k * q.eval y :=
  ⟨fun h => ⟨_, eval_dropBelow p i k h⟩, fun ⟨q, hq⟩ => lowZero_of_eq_pow_mul p q i k hq⟩

/-! ### Operations that keep `lowZero` -/

theorem lowZero_add {p q : Poly} {i k : ℕ} (hp : p.lowZero i k = true)
    (hq : q.lowZero i k = true) : (p + q).lowZero i k = true :=
  lowZero_of_eq_pow_mul _ (add (dropBelow p i k) (dropBelow q i k)) i k fun y => by
    show (add p q).eval y = _
    rw [eval_add, eval_add, eval_dropBelow p i k hp, eval_dropBelow q i k hq]; ring

theorem lowZero_sub {p q : Poly} {i k : ℕ} (hp : p.lowZero i k = true)
    (hq : q.lowZero i k = true) : (p - q).lowZero i k = true :=
  lowZero_of_eq_pow_mul _ (sub (dropBelow p i k) (dropBelow q i k)) i k fun y => by
    show (sub p q).eval y = _
    rw [eval_sub, eval_sub, eval_dropBelow p i k hp, eval_dropBelow q i k hq]; ring

theorem lowZero_neg {p : Poly} {i k : ℕ} (hp : p.lowZero i k = true) :
    p.neg.lowZero i k = true :=
  lowZero_of_eq_pow_mul _ (dropBelow p i k).neg i k fun y => by
    rw [eval_neg, eval_neg, eval_dropBelow p i k hp]; ring

theorem lowZero_scale {p : Poly} {i k : ℕ} (c : Dy) (hp : p.lowZero i k = true) :
    (scale c p).lowZero i k = true :=
  lowZero_of_eq_pow_mul _ (scale c (dropBelow p i k)) i k fun y => by
    rw [eval_scale, eval_scale, eval_dropBelow p i k hp]; ring

/-- A product is divisible when one factor is. -/
theorem lowZero_mul_left {p : Poly} {i k : ℕ} (q : Poly) (hp : p.lowZero i k = true) :
    (p * q).lowZero i k = true :=
  lowZero_of_eq_pow_mul _ (mul (dropBelow p i k) q) i k fun y => by
    show (mul p q).eval y = _
    rw [eval_mul, eval_mul, eval_dropBelow p i k hp]; ring

theorem lowZero_mul_right {q : Poly} {i k : ℕ} (p : Poly) (hq : q.lowZero i k = true) :
    (p * q).lowZero i k = true :=
  lowZero_of_eq_pow_mul _ (mul p (dropBelow q i k)) i k fun y => by
    show (mul p q).eval y = _
    rw [eval_mul, eval_mul, eval_dropBelow q i k hq]; ring

/-- A linear combination is divisible when every term with a nonzero weight is. -/
theorem lowZero_lin {ts : Array (Dy × Poly)} {i k : ℕ}
    (h : ∀ t : Fin ts.size, ts[t].1.man ≠ 0 → ts[t].2.lowZero i k = true) :
    (lin ts).lowZero i k = true := by
  refine lowZero_of_eq_pow_mul _ (lin (ts.map fun u => (u.1, dropBelow u.2 i k))) i k fun y => ?_
  rw [eval_lin, eval_lin, Finset.mul_sum]
  refine Fintype.sum_equiv (finCongr (Array.size_map ..).symm) _ _ fun t => ?_
  simp only [finCongr_apply, Fin.getElem_fin, Fin.coe_cast, Array.getElem_map]
  by_cases h0 : ts[t.val].1.man = 0
  · simp [Dy.val, h0]
  · rw [eval_dropBelow ts[t.val].2 i k (h t h0)]; ring

/-- A shift in another variable keeps divisibility by `z_i^k`. -/
theorem lowZero_shiftVar {p : Poly} {i k : ℕ} (j : ℕ) (c h : Dy) (hji : j ≠ i)
    (hp : p.lowZero i k = true) : (p.shiftVar j c h).lowZero i k = true :=
  lowZero_of_eq_pow_mul _ ((dropBelow p i k).shiftVar j c h) i k fun y => by
    rw [eval_shiftVar, eval_shiftVar, eval_dropBelow p i k hp,
      Function.update_of_ne (Ne.symm hji)]

theorem lowZero_halfShift {p : Poly} {i k : ℕ} (j : ℕ) (up : Bool) (hji : j ≠ i)
    (hp : p.lowZero i k = true) : (p.halfShift j up).lowZero i k = true :=
  lowZero_of_eq_pow_mul _ ((dropBelow p i k).halfShift j up) i k fun y => by
    rw [eval_halfShift, eval_halfShift, eval_dropBelow p i k hp,
      Function.update_of_ne (Ne.symm hji)]

end Poly

end Nieuwland.HigherDimensions.Arith
