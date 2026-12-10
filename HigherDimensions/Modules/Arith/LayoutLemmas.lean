import HigherDimensions.Modules.Arith.Eval

/-!
# Structural lemmas of the dense layout

The general facts every operation's lemma is built from:

* folds: `fold_invariant` (an invariant through `Nat.fold`), `fold_toList` (folds that append);
* `build3`: its elements (`build3_getD`);
* `scatter` and `Array.modify`: adding to one coefficient adds a multiple of one monomial
  (`evalL_modify_add`, `evalL_scatter`);
* `remapL`: the index of a product of monomials (`remapL_mul`);
* the split at one variable: `evalL_split` writes a polynomial as `fibre pre post d c z (z_i ^ ·)`,
  a sum over the fibres of variable `i = pre.length` with weights `φ j` on its powers; a matrix
  applied in every fibre changes only the weights (`fibre_map`);
* monomials: `monoL_zero`, `monoL_last`, `abs_monoL_le_one`, `monoL_nonneg`.
-/

namespace Nieuwland.HigherDimensions.Arith

open Layout Finset

/-! ### Folds -/

/-- An invariant indexed by the step count holds through `Nat.fold`. -/
theorem fold_invariant {α : Type*} (P : ℕ → α → Prop) :
    ∀ (n : ℕ) (f : (i : ℕ) → i < n → α → α) (init : α), P 0 init →
      (∀ i h acc, P i acc → P (i + 1) (f i h acc)) → P n (Nat.fold n f init)
  | 0, _, _, h0, _ => by simpa using h0
  | n + 1, f, init, h0, hs => by
    rw [Nat.fold_succ]
    exact hs n _ _ (fold_invariant P n (fun i h => f i (by omega)) init h0
      fun i h acc hP => hs i _ acc hP)

/-- A fold whose steps append lists to the array. -/
theorem fold_toList {α : Type} (X : ℕ → List α) :
    ∀ (n : ℕ) (f : (i : ℕ) → i < n → Array α → Array α) (init : Array α),
      (∀ i h acc, (f i h acc).toList = acc.toList ++ X i) →
      (Nat.fold n f init).toList = init.toList ++ (List.range n).flatMap X
  | 0, _, _, _ => by simp
  | n + 1, f, init, hs => by
    rw [Nat.fold_succ, hs, fold_toList X n (fun i h => f i (by omega)) init
      fun i h acc => hs i _ acc, List.range_succ, List.flatMap_append]
    simp

/-- `Nat.all` as a bounded quantifier. -/
theorem nat_all_iff : ∀ (n : ℕ) (f : (i : ℕ) → i < n → Bool),
    Nat.all n f = true ↔ ∀ i (h : i < n), f i h = true
  | 0, f => by simp
  | n + 1, f => by
    rw [Nat.all_succ, Bool.and_eq_true, nat_all_iff n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h1 i h
      · subst h; exact h2
    · intro h; exact ⟨fun i hi => h i _, h n _⟩

theorem length_flatMap_range {α : Type} (C : ℕ) (X : ℕ → List α) (hX : ∀ i, (X i).length = C) :
    ∀ n, ((List.range n).flatMap X).length = n * C
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range C X hX n]
    simp [hX, Nat.succ_mul]

theorem getElem?_flatMap_range {α : Type} (C : ℕ) (X : ℕ → List α) (hX : ∀ i, (X i).length = C)
    (a r : ℕ) (hr : r < C) : ∀ n, a < n → ((List.range n).flatMap X)[a * C + r]? = (X a)[r]?
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append]
    have hl := length_flatMap_range C X hX n
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · rw [List.getElem?_append_left (by rw [hl]; nlinarith),
        getElem?_flatMap_range C X hX a r hr n h]
    · subst h
      rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      simp

theorem build3_toList {α : Type} (A B C : ℕ) (f : ℕ → ℕ → ℕ → α) :
    (build3 A B C f).toList = (List.range A).flatMap fun a => (List.range B).flatMap fun b =>
      (List.range C).flatMap fun c => [f a b c] := by
  unfold build3
  rw [fold_toList _ A _ _ fun a _ acc => fold_toList _ B _ _ fun b _ acc =>
    fold_toList (fun c => [f a b c]) C _ _ fun c _ acc => by simp]
  simp

/-- The element `(a, b, c)` of `build3`. -/
theorem build3_getD {α : Type} (A B C : ℕ) (f : ℕ → ℕ → ℕ → α) (a b c : ℕ) (ha : a < A)
    (hb : b < B) (hc : c < C) (d : α) :
    (build3 A B C f).getD ((a * B + b) * C + c) d = f a b c := by
  have hX1 : ∀ a b, ((List.range C).flatMap fun c => [f a b c]).length = C := fun a b => by
    simpa using length_flatMap_range 1 (fun c => [f a b c]) (by simp) C
  have hX : ∀ a, ((List.range B).flatMap fun b => (List.range C).flatMap fun c =>
      [f a b c]).length = B * C := fun a => length_flatMap_range C _ (hX1 a) B
  have h1 : (build3 A B C f)[(a * B + b) * C + c]? = some (f a b c) := by
    rw [← Array.getElem?_toList, build3_toList,
      show (a * B + b) * C + c = a * (B * C) + (b * C + (c * 1 + 0)) by ring,
      getElem?_flatMap_range (B * C) _ hX a _ (by nlinarith) A ha,
      getElem?_flatMap_range C _ (hX1 a) b _ (by omega) B hb,
      getElem?_flatMap_range 1 _ (by simp) c 0 (by omega) C hc]
    simp
  simp [Array.getD_eq_getD_getElem?, h1]

/-! ### Adding to one coefficient -/

theorem getD_modify_add (out : Array Int) (m k : ℕ) (v : Int) :
    (out.modify m (· + v)).getD k 0 = out.getD k 0 + if k = m ∧ m < out.size then v else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hk : k < out.size
  · by_cases hkm : k = m
    · subst hkm; simp [hk]
    · simp [hk, Ne.symm hkm, hkm]
  · have : ¬ (k = m ∧ m < out.size) := fun h => hk (h.1 ▸ h.2)
    simp [hk, this]

/-- The polynomial with coefficients `δ_{k m} v`. -/
theorem evalL_single (ds : List ℕ) (m : ℕ) (v : ℝ) (z : ℕ → ℝ) (hm : m < sizeL ds) :
    evalL ds (fun k => if k = m then v else 0) 0 z = v * monoL ds m z := by
  rw [evalL_flat]
  simp [Finset.sum_ite_eq', Finset.mem_range.mpr hm]

/-- The value of an array as coefficients in the layout `ds`. -/
noncomputable def evalA (ds : List ℕ) (a : Array Int) (z : ℕ → ℝ) : ℝ :=
  evalL ds (fun k => (a.getD k 0 : ℝ)) 0 z

theorem evalA_modify_add (ds : List ℕ) (out : Array Int) (m : ℕ) (v : Int) (z : ℕ → ℝ)
    (hs : out.size = sizeL ds) (hm : m < sizeL ds) :
    evalA ds (out.modify m (· + v)) z = evalA ds out z + v * monoL ds m z := by
  unfold evalA
  have e : (fun k => ((out.modify m (· + v)).getD k 0 : ℝ)) =
      fun k => (out.getD k 0 : ℝ) + (if k = m then (v : ℝ) else 0) := by
    funext k
    rw [getD_modify_add]
    simp only [hs, hm, and_true]
    push_cast
    split_ifs <;> simp
  rw [e, evalL_add, evalL_single ds m _ z hm]

theorem evalA_replicate_zero (ds : List ℕ) (n : ℕ) (z : ℕ → ℝ) :
    evalA ds (Array.replicate n 0) z = 0 := by
  unfold evalA
  rw [← evalL_zero ds 0 z]
  exact evalL_congr ds 0 (fun k _ => by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> simp) z

namespace Poly

theorem pow2_eq (s : ℕ) : pow2 s = 2 ^ s := by simp [pow2, Nat.one_shiftLeft]

theorem mulZ_eq (m x : Int) : mulZ m x = m * x := by
  unfold mulZ; split_ifs with h <;> simp [h]

theorem addZ_eq (a b : Int) : addZ a b = a + b := by
  unfold addZ; split_ifs <;> simp_all

theorem shl_eq (x : Int) (s : ℕ) : shl x s (pow2 s) = x * 2 ^ s := by
  unfold shl; split_ifs with h
  · simp [h]
  · rw [mulZ_eq, pow2_eq, mul_comm]

theorem addMul_eq (acc w x : Int) : addMul acc w x = acc + w * x := by
  unfold addMul; split_ifs <;> simp_all [addZ_eq]

end Poly

/-- A scatter adds its values times their monomials. -/
theorem evalA_scatter (ds : List ℕ) (out : Array Int) (n : ℕ) (idx : ℕ → ℕ) (val : ℕ → Int)
    (z : ℕ → ℝ) (hs : out.size = sizeL ds) (hidx : ∀ k < n, idx k < sizeL ds) :
    (Poly.scatter out n idx val).size = sizeL ds ∧ evalA ds (Poly.scatter out n idx val) z =
      evalA ds out z + ∑ k ∈ range n, (val k : ℝ) * monoL ds (idx k) z := by
  unfold Poly.scatter
  refine fold_invariant (fun m acc => acc.size = sizeL ds ∧ evalA ds acc z =
      evalA ds out z + ∑ k ∈ range m, (val k : ℝ) * monoL ds (idx k) z) n _ out
    ⟨hs, by simp⟩ fun i h acc ⟨h1, h2⟩ => ?_
  dsimp only
  simp only [Poly.addZ_eq]
  split_ifs with hv
  · refine ⟨h1, ?_⟩
    rw [h2, Finset.sum_range_succ, hv]; simp
  · refine ⟨by simp [h1], ?_⟩
    rw [evalA_modify_add ds acc _ _ z h1 (hidx i h), h2, Finset.sum_range_succ]; ring

/-! ### Monomials -/

theorem monoL_zero (ds : List ℕ) (z : ℕ → ℝ) : monoL ds 0 z = 1 := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih => simp [monoL, ih]

theorem remapL_zero (ds es : List ℕ) : remapL ds es 0 = 0 := by
  induction ds generalizing es with
  | nil => rfl
  | cons d ds ih => cases es <;> simp [remapL, ih]

theorem oddL_zero (ds : List ℕ) : oddL ds 0 = false := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [oddL, ih]

/-- `monoL` reads only the first `length` variables. -/
theorem monoL_congr (ds : List ℕ) (k : ℕ) {z z' : ℕ → ℝ} (h : ∀ i < ds.length, z i = z' i) :
    monoL ds k z = monoL ds k z' := by
  induction ds generalizing k z z' with
  | nil => rfl
  | cons d ds ih =>
    simp only [monoL]
    rw [h 0 (by simp), ih _ fun i hi => h (i + 1) (by simp; omega)]

/-- The product `Π_i z_i ^ ds_i`. -/
noncomputable def prodL : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 1
  | d :: ds, z => z 0 ^ d * prodL ds (fun i => z (i + 1))

/-- The last monomial is the product of all top powers. -/
theorem monoL_last (ds : List ℕ) (z : ℕ → ℝ) : monoL ds (sizeL ds - 1) z = prodL ds z := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih =>
    have hS := sizeL_pos ds
    have h : (d + 1) * sizeL ds - 1 = d * sizeL ds + (sizeL ds - 1) := by
      rw [Nat.succ_mul]; omega
    have h1 : ((d + 1) * sizeL ds - 1) / sizeL ds = d := by
      rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt (by omega)]; simp
    have h2 : ((d + 1) * sizeL ds - 1) % sizeL ds = sizeL ds - 1 := by
      rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [monoL, sizeL_cons, h1, h2, ih, prodL]

theorem abs_monoL_le_one (ds : List ℕ) (k : ℕ) (z : ℕ → ℝ) (hz : InCube ds.length z) :
    |monoL ds k z| ≤ 1 := by
  induction ds generalizing k z with
  | nil => simp [monoL]
  | cons d ds ih =>
    simp only [monoL, abs_mul, abs_pow]
    have h0 : |z 0| ≤ 1 := hz 0 (by simp)
    have h1 := ih (k % sizeL ds) (fun i => z (i + 1)) fun i hi => hz (i + 1) (by simp; omega)
    calc _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg _) h0) h1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem monoL_nonneg (ds : List ℕ) (k : ℕ) (z : ℕ → ℝ) (hk : oddL ds k = false) :
    0 ≤ monoL ds k z := by
  induction ds generalizing k z with
  | nil => simp [monoL]
  | cons d ds ih =>
    simp only [oddL, Bool.or_eq_false_iff, beq_iff_eq] at hk
    simp only [monoL]
    refine mul_nonneg ?_ (ih _ _ hk.2)
    exact Even.pow_nonneg (Nat.even_iff.mpr (by simpa using hk.1)) _

/-! ### Products of monomials -/

/-- `dp_i + dq_i ≤ dr_i`, for three layouts of one length. -/
def Dom3 : List ℕ → List ℕ → List ℕ → Prop
  | [], [], [] => True
  | a :: dp, b :: dq, c :: dr => a + b ≤ c ∧ Dom3 dp dq dr
  | _, _, _ => False

theorem dom3_of_getElem (dr : List ℕ) : ∀ (dp dq : List ℕ) (hp : dp.length = dr.length)
    (hq : dq.length = dr.length), (∀ i (h : i < dr.length), dp[i] + dq[i] ≤ dr[i]) →
    Dom3 dp dq dr := by
  induction dr with
  | nil =>
    intro dp dq hp hq _
    cases dp <;> cases dq <;> simp [Dom3] at hp hq ⊢
  | cons c dr ih =>
    intro dp dq hp hq h
    cases dp with
    | nil => simp at hp
    | cons a dp =>
      cases dq with
      | nil => simp at hq
      | cons b dq =>
        refine ⟨?_, ih dp dq (by simpa using hp) (by simpa using hq) fun i hi => ?_⟩
        · have := h 0 (by simp)
          simpa only [List.getElem_cons_zero] using this
        · have := h (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using this

/-- The index of a product of monomials (`mul`, `widen`). -/
theorem remapL_mul (dr : List ℕ) : ∀ (dp dq : List ℕ), Dom3 dp dq dr → ∀ k₁ k₂, k₁ < sizeL dp →
    k₂ < sizeL dq → ∀ z : ℕ → ℝ, remapL dp dr k₁ + remapL dq dr k₂ < sizeL dr ∧
      monoL dr (remapL dp dr k₁ + remapL dq dr k₂) z = monoL dp k₁ z * monoL dq k₂ z := by
  induction dr with
  | nil =>
    intro dp dq h k₁ k₂ h₁ h₂ z
    cases dp <;> cases dq <;> simp [Dom3] at h
    simp at h₁ h₂; subst h₁; subst h₂; simp [remapL, monoL]
  | cons c dr ih =>
    intro dp dq h k₁ k₂ h₁ h₂ z
    cases dp with
    | nil => cases dq <;> simp [Dom3] at h
    | cons a dp =>
    cases dq with
    | nil => simp [Dom3] at h
    | cons b dq =>
    obtain ⟨hd, h⟩ := h
    have hSp := sizeL_pos dp
    have hSq := sizeL_pos dq
    have hSr := sizeL_pos dr
    obtain ⟨ih₁, ih₂⟩ := ih dp dq h (k₁ % sizeL dp) (k₂ % sizeL dq)
      (Nat.mod_lt _ hSp) (Nat.mod_lt _ hSq) (fun i => z (i + 1))
    have hq₁ : k₁ / sizeL dp ≤ a := by
      rw [sizeL_cons] at h₁; exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hSp).mpr h₁)
    have hq₂ : k₂ / sizeL dq ≤ b := by
      rw [sizeL_cons] at h₂; exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hSq).mpr h₂)
    set R := remapL dp dr (k₁ % sizeL dp) + remapL dq dr (k₂ % sizeL dq)
    have hsum : remapL (a :: dp) (c :: dr) k₁ + remapL (b :: dq) (c :: dr) k₂ =
        (k₁ / sizeL dp + k₂ / sizeL dq) * sizeL dr + R := by
      simp only [remapL, R]; ring
    have hdiv : ((k₁ / sizeL dp + k₂ / sizeL dq) * sizeL dr + R) / sizeL dr =
        k₁ / sizeL dp + k₂ / sizeL dq := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSr, Nat.div_eq_of_lt ih₁]; simp
    have hmod : ((k₁ / sizeL dp + k₂ / sizeL dq) * sizeL dr + R) % sizeL dr = R := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ih₁]
    refine ⟨?_, ?_⟩
    · rw [hsum, sizeL_cons]
      calc (k₁ / sizeL dp + k₂ / sizeL dq) * sizeL dr + R
          < (k₁ / sizeL dp + k₂ / sizeL dq) * sizeL dr + sizeL dr := by omega
        _ = (k₁ / sizeL dp + k₂ / sizeL dq + 1) * sizeL dr := by ring
        _ ≤ (c + 1) * sizeL dr := Nat.mul_le_mul_right _ (by omega)
    · rw [hsum]
      simp only [monoL, hdiv, hmod, ih₂, pow_add]
      ring

/-! ### The split at one variable -/

/-- The polynomial with coefficients `c` in the layout `pre ++ d :: post`, with the powers `z_i ^ j`
(`i = pre.length`) replaced by the weights `φ j`. -/
noncomputable def fibre (pre post : List ℕ) (d : ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (sizeL pre), monoL pre a z * ∑ j ∈ range (d + 1), φ j *
    evalL post c ((a * (d + 1) + j) * sizeL post) (fun t => z (t + pre.length + 1))

theorem evalL_split_off (pre post : List ℕ) (d : ℕ) (c : ℕ → ℝ) (off : ℕ) (z : ℕ → ℝ) :
    evalL (pre ++ d :: post) c off z = ∑ a ∈ range (sizeL pre), monoL pre a z *
      ∑ j ∈ range (d + 1), z pre.length ^ j *
        evalL post c (off + (a * (d + 1) + j) * sizeL post) (fun t => z (t + pre.length + 1)) := by
  induction pre generalizing off z with
  | nil => simp [evalL, monoL]
  | cons e pre ih =>
    have hS := sizeL_pos pre
    simp only [List.cons_append, evalL, ih, sizeL_cons, sum_range_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun a hr =>
      Finset.sum_congr rfl fun j _ => ?_
    have hr' := Finset.mem_range.mp hr
    have h1 : (j' * sizeL pre + a) / sizeL pre = j' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hr']; simp
    have h2 : (j' * sizeL pre + a) % sizeL pre = a := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
    have hoff : off + j' * sizeL (pre ++ d :: post) + (a * (d + 1) + j) * sizeL post =
        off + ((j' * sizeL pre + a) * (d + 1) + j) * sizeL post := by
      rw [sizeL_append, sizeL_cons]; ring
    have hz : (fun t => z (t + (pre.length + 1) + 1)) = fun t => z (t + 1 + pre.length + 1) := by
      funext t; congr 1; omega
    simp only [monoL, h1, h2, List.length_cons, hoff, hz]
    ring

/-- The split at variable `pre.length`. -/
theorem evalL_split (pre post : List ℕ) (d : ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) :
    evalL (pre ++ d :: post) c 0 z = fibre pre post d c z fun j => z pre.length ^ j := by
  rw [evalL_split_off]; simp [fibre]

theorem fibre_congr (pre post : List ℕ) (d : ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) {φ ψ : ℕ → ℝ}
    (h : ∀ j ≤ d, φ j = ψ j) : fibre pre post d c z φ = fibre pre post d c z ψ := by
  unfold fibre
  exact Finset.sum_congr rfl fun a _ => by
    rw [Finset.sum_congr rfl fun j hj => by rw [h j (by simp at hj; omega)]]

theorem fibre_smul (pre post : List ℕ) (d : ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) (s : ℝ) (φ : ℕ → ℝ) :
    fibre pre post d c z (fun j => s * φ j) = s * fibre pre post d c z φ := by
  simp only [fibre, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem fibre_add (pre post : List ℕ) (d : ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) (φ ψ : ℕ → ℝ) :
    fibre pre post d c z (fun j => φ j + ψ j) =
      fibre pre post d c z φ + fibre pre post d c z ψ := by
  unfold fibre
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The fibre form does not read the variable `pre.length`. -/
theorem fibre_update (pre post : List ℕ) (d : ℕ) (c : ℕ → ℝ) (z : ℕ → ℝ) (t : ℝ) (φ : ℕ → ℝ) :
    fibre pre post d c (Function.update z pre.length t) φ = fibre pre post d c z φ := by
  unfold fibre
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monoL_congr pre a (z' := z) fun i hi => by simp [Function.update, hi.ne]]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  funext t'
  exact Function.update_of_ne (by omega) _ _

/-- A matrix `W` applied in every fibre (rows `k ≤ d'`, columns `j ≤ d`) changes the weights. -/
theorem fibre_map (pre post : List ℕ) (d d' : ℕ) (c c' : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (z : ℕ → ℝ)
    (ψ : ℕ → ℝ)
    (hc : ∀ a < sizeL pre, ∀ k ≤ d', ∀ r < sizeL post, c' ((a * (d' + 1) + k) * sizeL post + r) =
      ∑ j ∈ range (d + 1), W k j * c ((a * (d + 1) + j) * sizeL post + r)) :
    fibre pre post d' c' z ψ = fibre pre post d c z fun j => ∑ k ∈ range (d' + 1), ψ k * W k j := by
  unfold fibre
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 1
  have hblock : ∀ k ≤ d', evalL post c' ((a * (d' + 1) + k) * sizeL post)
      (fun t => z (t + pre.length + 1)) = ∑ j ∈ range (d + 1), W k j *
        evalL post c ((a * (d + 1) + j) * sizeL post) (fun t => z (t + pre.length + 1)) := by
    intro k hk
    simp only [evalL_flat, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hc a (Finset.mem_range.mp ha) k hk r (Finset.mem_range.mp hr), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun k hk => by rw [hblock k (by simp at hk; omega)]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end Nieuwland.HigherDimensions.Arith
