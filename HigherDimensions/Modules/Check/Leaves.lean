import HigherDimensions.Modules.Check.Weights
import HigherDimensions.Modules.Check.Global
import HigherDimensions.Modules.Check.Link

/-!
# The leaves' soundness

At a local point `y` of a cell where the maps' numerator and denominator evaluate to `N` and `D`:

- `rows_le`: a link's rows give `p ⬝ N (Σ μ_k q_k) ≤ D E` for every vertex `p` of `P`;
- `linkOK_sound`: a checked link gives nonnegative weights summing to `E > 0` and the rows, so a
  point of the chain's link (`link_point`) when `N, D` are the pose's numerator and denominator;
- `loopOK_sound`: a checked loop gives an antipodal chain.
-/

namespace Nieuwland.HigherDimensions.Check

open Arith Charts Matrix Finset

/-! ## Sums of polynomials -/

theorem eval_foldl_addP (ps : List Poly) (p : Poly) (y : ℕ → ℝ) :
    (ps.foldl (· + ·) p).eval y = p.eval y + (ps.map (·.eval y)).sum := by
  induction ps generalizing p with
  | nil => simp
  | cons q qs ih => rw [List.foldl_cons, ih]; simp; ring

theorem eval_zero (y : ℕ → ℝ) : (0 : Poly).eval y = 0 := by
  simpa using Poly.eval_ofNat 0 y

theorem eval_sumP (ps : List Poly) (y : ℕ → ℝ) : (sumP ps).eval y = (ps.map (·.eval y)).sum := by
  cases ps with
  | nil => simp [sumP, eval_zero]
  | cons p ps => simp [sumP, eval_foldl_addP]

theorem eval_mulW?_some {mu x r : Poly} (h : mulW? mu x = some r) (y : ℕ → ℝ) :
    r.eval y = mu.eval y * x.eval y := by
  unfold mulW? at h
  split at h
  · next c hc =>
    split_ifs at h
    cases h
    rw [Poly.eval_scale, eval_constOf hc]
  · cases h
    exact Poly.eval_mul' mu x y

theorem eval_mulW?_none {mu x : Poly} (h : mulW? mu x = none) (y : ℕ → ℝ) : mu.eval y = 0 := by
  unfold mulW? at h
  split at h
  · next c hc =>
    split_ifs at h with h0
    rw [eval_constOf hc]
    simp only [beq_iff_eq] at h0
    exact val_eq_zero_of_man h0
  · cases h

theorem eval_sumP_filterMap (l : List ℕ) (f : ℕ → Option Poly) (g : ℕ → ℝ) (y : ℕ → ℝ)
    (hs : ∀ k r, f k = some r → r.eval y = g k) (hn : ∀ k, f k = none → g k = 0) :
    (sumP (l.filterMap f)).eval y = (l.map g).sum := by
  rw [eval_sumP]
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.filterMap_cons]
    cases h : f k with
    | none => simp [ih, hn k h]
    | some r => simp [ih, hs k r h]

/-! ## Rows -/

section Rows

variable (B : BodyTables) (M : Maps) (y : ℕ → ℝ)

theorem range3 : List.range 3 = [0, 1, 2] := rfl
theorem range4 : List.range 4 = [0, 1, 2, 3] := rfl

theorem eval_nq (v i : ℕ) :
    (nq B M v i).eval y =
      ((List.range 4).map fun j =>
        B.qv v j / 2 ^ B.qExp * (M.n.getD (4 * i + j) 0).eval y).sum := by
  simp only [nq, eval_lin, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp [Dy.val, zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem eval_xRow (tri : ℕ × ℕ × ℕ) (W : Weights) (i : ℕ) :
    (xRow B M tri W i).eval y =
      ((List.range 3).map fun k => (W.mu.getD k 0).eval y * (nq B M (pick3 tri k) i).eval y).sum :=
  eval_sumP_filterMap _ _ _ y (fun _ _ h => eval_mulW?_some h y)
    (fun _ h => by rw [eval_mulW?_none h y, zero_mul])

theorem getD_ofFn4 (f : Fin 4 → Poly) (k : ℕ) (hk : k < 4) :
    (Array.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  simp [Array.getD_eq_getD_getElem?, hk]

/-- The real value of row `f`: `Σ_i p_i X_i - E D`. -/
noncomputable def rowVal (tri : ℕ × ℕ × ℕ) (W : Weights) (f : ℕ) : ℝ :=
  -(W.e.eval y * M.d.eval y) +
    ((List.range 4).map fun i => (B.pv f i : ℝ) * (xRow B M tri W i).eval y).sum

/-- **A row's polynomial** has the row's value. -/
theorem eval_rowPoly {tri : ℕ × ℕ × ℕ} {W : Weights} {X : Array Poly}
    (hX : ∀ i < 4, (X.getD i 0).eval y = (xRow B M tri W i).eval y) (f : ℕ) :
    (rowPoly B X (-(mulW W.e M.d)) f).eval y = rowVal B M y tri W f := by
  rw [rowPoly, eval_lin, rowVal]
  simp only [List.map_cons, List.map_map, List.sum_cons]
  congr 1
  · simp [Dy.val, eval_mulW]
  · refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [Dy.val_mk, hX i hi]
    simp

/-- **The fused rows** have the values of `xRow`. -/
theorem eval_xRows (tri : ℕ × ℕ × ℕ) (W : Weights) :
    ∀ i < 4, ((xRows B M tri W).getD i 0).eval y = (xRow B M tri W i).eval y := by
  intro i hi
  unfold xRows
  split
  · rename_i yv hY
    rw [getD_ofFn4 _ i hi, eval_xRow, eval_lin]
    unfold constY at hY
    split at hY
    · rename_i c₀ c₁ c₂ h₀ h₁ h₂
      cases hY
      simp only [range3, range4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.map_map, Function.comp_apply, pick3, eval_nq, eval_constOf h₀, eval_constOf h₁,
        eval_constOf h₂]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Option.getD_some,
        Dy.val_add', Dy.val_mul', Dy.val_mk]
      norm_num
      ring
    · cases hY
  · exact congrArg (Poly.eval · y) (getD_ofFn4 _ i hi)

/-- The numerator's entries at `y` as a matrix. -/
noncomputable def Maps.numAt (M : Maps) (y : ℕ → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (M.n.getD (4 * i + j) 0).eval y

/-- **A row**: `F_f ≤ 0` is `p_f ⬝ N (Σ_k μ_k q_k) ≤ D E`. -/
theorem row_le {tri : ℕ × ℕ × ℕ} {W : Weights} {f : ℕ} (hF : rowVal B M y tri W f ≤ 0) :
    B.pR f ⬝ᵥ (M.numAt y *ᵥ ((W.mu.getD 0 0).eval y • B.qR tri.1 +
      (W.mu.getD 1 0).eval y • B.qR tri.2.1 + (W.mu.getD 2 0).eval y • B.qR tri.2.2)) ≤
      M.d.eval y * W.e.eval y := by
  simp only [rowVal, eval_xRow, eval_nq, range3, range4, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, pick3] at hF
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [dotProduct, mulVec, Fin.sum_univ_four, Maps.numAt, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, BodyTables.pR, BodyTables.qR, h0, h1, h2, h3]
  norm_num at hF ⊢
  linarith

end Rows

/-! ## The rows' check -/

section RowsOK

variable {B : BodyTables} {rad : Array Bool} {c : Cell} (hlo : c.RadLoNonneg rad)
  (hrad : ∀ i, 6 ≤ i → rad.getD i false = false) {M : Maps} {y : ℕ → ℝ} (hy : c.InLocal rad y)
include hlo hrad hy

/-- **A division and crude bound**: `q = P v` with `P ≥ 0` the product of the radius powers taken
out and `v ≤` the bound. -/
theorem divBound_spec (q : Poly) :
    ∃ v, q.eval y = (∏ i ∈ range 6, y i ^ (divBound rad c q).1.getD i 0) * v ∧
      v ≤ (divBound rad c q).2.val ∧ 0 ≤ ∏ i ∈ range 6, y i ^ (divBound rad c q).1.getD i 0 := by
  obtain ⟨hk, he⟩ := eval_divideOut rad q y
  refine ⟨(divideOut rad q).eval y, he, ?_, prod_rad_nonneg (hy.radNonneg hlo) hk⟩
  exact Poly.eval_le_crudeUpper _ rad c.lo c.hi y (fun i _ hr => ⟨hlo i hr, (hy i).1 hr⟩)
    (fun i _ hr => (hy i).2 hr)

/-- **A pair row from its half blocks.** -/
theorem pairOK_sound {qa qb : Poly} (h : pairOK (divBound rad c qa) (divBound rad c qb) = true) :
    qa.eval y + qb.eval y ≤ 0 := by
  obtain ⟨va, hea, hva, hPa⟩ := divBound_spec hlo hrad hy qa
  obtain ⟨vb, heb, hvb, hPb⟩ := divBound_spec hlo hrad hy qb
  unfold pairOK at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Dy.isNonpos_iff, beq_iff_eq, Dy.val_add'] at h
  rw [hea, heb]
  rcases h with ⟨ha, hb⟩ | ⟨hk, hab⟩
  · nlinarith [mul_le_mul_of_nonneg_left (hva.trans ha) hPa,
      mul_le_mul_of_nonneg_left (hvb.trans hb) hPb]
  · rw [hk] at hPa ⊢
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hva hvb) hPb]

end RowsOK

/-- The entries of a pair row. -/
theorem pairOf_spec {B : BodyTables} {f i j : ℕ} {si sj : Bool}
    (h : pairOf B f = some ((i, si), (j, sj))) :
    i < j ∧ j < 4 ∧ (B.pv f i : ℝ) = (if si then -1 else 1) ∧
      (B.pv f j : ℝ) = (if sj then -1 else 1) ∧ ∀ l < 4, l ≠ i → l ≠ j → B.pv f l = 0 := by
  unfold pairOf at h
  generalize hl : (List.range 4).filter (B.pv f · != 0) = l at h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp at h
  · simp at h
  · dsimp only at h
    split_ifs at h with habs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at habs
    have hmem : ∀ l, l ∈ [a, b] ↔ l < 4 ∧ B.pv f l ≠ 0 := by
      intro l
      rw [← hl]
      simp
    have hsorted : List.Pairwise (· < ·) [a, b] := by
      rw [← hl]
      exact (List.pairwise_lt_range (n := 4)).filter _
    have hij : a < b := by simpa using hsorted
    have hj : b < 4 := ((hmem b).mp (by simp)).1
    have hsign : ∀ v : ℤ, v.natAbs = 1 → (v : ℝ) = if decide (v < 0) then -1 else 1 := by
      intro v hv
      rcases Int.natAbs_eq v with h | h <;> rw [hv] at h <;> subst h <;> norm_num
    refine ⟨hij, hj, hsign _ habs.1, hsign _ habs.2, fun l hl4 hli hlj => ?_⟩
    by_contra hne
    have := (hmem l).mpr ⟨hl4, hne⟩
    simp [hli, hlj] at this
  · simp at h


theorem halfBlocks_getD (rad : Array Bool) (c : Cell) (X : Array Poly) (mDE : Poly) {i : ℕ}
    (hi : i < 4) (s : Bool) :
    (halfBlocks rad c X mDE).getD (2 * i + if s then 1 else 0) (#[], 0) =
      divBound rad c (if s then Poly.scale ⟨1, -1⟩ mDE - X.getD i 0
        else X.getD i 0 + Poly.scale ⟨1, -1⟩ mDE) := by
  have hlt : 2 * i + (if s then 1 else 0) < 8 := by cases s <;> simp <;> omega
  have hdiv : (2 * i + (if s then 1 else 0)) / 2 = i := by cases s <;> simp; omega
  have hmod : ((2 * i + (if s then 1 else 0)) % 2 == 0) = !s := by
    cases s <;> simp
  simp only [halfBlocks, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt, dite_true,
    Option.getD_some, hdiv, hmod]
  cases s <;> rfl

section RowsSound

variable {B : BodyTables} {rad : Array Bool} {c : Cell} (hlo : c.RadLoNonneg rad)
  (hrad : ∀ i, 6 ≤ i → rad.getD i false = false) {M : Maps} {y : ℕ → ℝ} (hy : c.InLocal rad y)
include hlo hrad hy

/-- **The rows' check is sound**: every row's value is `≤ 0`. -/
theorem rowsOK_sound {tri : ℕ × ℕ × ℕ} {W : Weights} (h : rowsOK B rad c M tri W = true) :
    ∀ f < B.p.size, rowVal B M y tri W f ≤ 0 := by
  intro f hf
  have hrow : nonposOn rad c (divideOut rad (rowPoly B (xRows B M tri W) (-(mulW W.e M.d)) f)) =
      true → rowVal B M y tri W f ≤ 0 := fun hr => by
    have := nonposOn_divideOut hlo hrad hr hy
    rwa [eval_rowPoly B M y (eval_xRows B M y tri W)] at this
  unfold rowsOK at h
  split_ifs at h with hpairs
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
    rcases h f hf with hp | hr
    · split at hp
      · rename_i i si j sj hpf
        obtain ⟨hij, hj, hpi, hpj, hz⟩ := pairOf_spec hpf
        rw [halfBlocks_getD rad c _ _ (by omega) si, halfBlocks_getD rad c _ _ hj sj] at hp
        have hab := pairOK_sound hlo hrad hy hp
        have hxi := eval_xRows B M y tri W i (by omega)
        have hxj := eval_xRows B M y tri W j hj
        have hm : (-(mulW W.e M.d)).eval y = -(W.e.eval y * M.d.eval y) := by
          rw [Poly.eval_neg', eval_mulW]
        have hh : (Poly.scale ⟨1, -1⟩ (-(mulW W.e M.d))).eval y =
            -(W.e.eval y * M.d.eval y) / 2 := by
          rw [Poly.eval_scale, hm]
          simp [Dy.val]
          ring
        have hz' : ∀ l < 4, l ≠ i → l ≠ j → (B.pv f l : ℝ) = 0 := fun l hl h1 h2 => by
          rw [hz l hl h1 h2]; simp
        have hsum : ((List.range 4).map fun l => (B.pv f l : ℝ) * (xRow B M tri W l).eval y).sum =
            (B.pv f i : ℝ) * (xRow B M tri W i).eval y +
              (B.pv f j : ℝ) * (xRow B M tri W j).eval y := by
          have hi4 : i < 4 := by omega
          simp only [range4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          interval_cases i <;> interval_cases j <;> simp [hz']
        unfold rowVal
        rw [hsum, hpi, hpj]
        cases si <;> cases sj <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Poly.eval_add', Poly.eval_sub',
            hh, hxi, hxj] at hab ⊢ <;>
          linarith
      · exact absurd hp (by simp)
    · exact hrow hr
  · simp only [List.all_eq_true, List.mem_range] at h
    exact hrow (h f hf)

end RowsSound

/-! ## Links and loops -/

section Loop

variable {P : Polytope 4} {B : BodyTables} (hB : B.ListsVertices P) (hq : B.qInPolar = true)
  {rad : Array Bool} {c : Cell} (hlo : c.RadLoNonneg rad)
  (hrad : ∀ i, 6 ≤ i → rad.getD i false = false) {M : Maps} {y : ℕ → ℝ} (hy : c.InLocal rad y)
  {m : Fin 4 → ℝ} {w : Fin 3 → ℝ} (hN : M.numAt y = Matrix.of (Formula.phiNum m w))
  (hD : M.d.eval y = Formula.phiDen m w)
include hB hq hlo hrad hy hN hD

theorem triangleOf_of_linkOK {f g : ℕ} {wt : Witness} (h : linkOK B rad c M f g wt = true) :
    ∃ tri, B.triangleOf f g = some tri := by
  unfold linkOK at h
  split at h
  · exact absurd h (by simp)
  · exact ⟨_, by assumption⟩

/-- **A checked link** gives a point of a chain's link. -/
theorem linkOK_sound {f g : ℕ} {wt : Witness} (h : linkOK B rad c M f g wt = true) :
    ∃ v, v ∈ P.polar ∧ Pose.phi m w *ᵥ v ∈ P.polar ∧ B.pR f ⬝ᵥ v = 1 ∧ B.pR g ⬝ᵥ v = 1 := by
  unfold linkOK at h
  split at h
  · exact absurd h (by simp)
  · rename_i tri htri
    split at h
    · exact absurd h (by simp)
    · rename_i W hW
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Array.all_eq_true] at h
      obtain ⟨⟨hends, hmu⟩, hrows⟩ := h
      obtain ⟨hsize, hsum, hnn, hE⟩ := weights_spec hW y
      have hE' : 0 < W.e.eval y := hE fun d hd => by
        have := negOn_sound hlo hrad (hends d hd) hy
        rw [Poly.eval_neg'] at this
        linarith
      have hμ : ∀ k < 3, 0 ≤ (W.mu.getD k 0).eval y := by
        rcases hmu with hn | hall
        · exact hnn hn
        · intro k hk
          have hk' : k < W.mu.size := by rw [hsize]; exact hk
          have := nonposOn_divideOut hlo hrad (hall k hk') hy
          rw [Poly.eval_neg'] at this
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some]
          linarith
      obtain ⟨a, b, c'⟩ := tri
      refine link_point hB hq htri m w (fun j => (W.mu.getD j 0).eval y) (W.e.eval y)
        (fun j => hμ j j.2) hE' hsum (fun k hk => ?_)
      have := row_le B M y (rowsOK_sound hlo hrad hy hrows k hk)
      rw [hN, hD] at this
      exact this

/-- **A checked loop** gives an antipodal chain. -/
theorem loopOK_sound {facets : Array ℕ} {ws : Array Witness}
    (h : loopOK B rad c M facets ws = true) : P.HasAntipodalChain (Pose.phi m w) := by
  classical
  unfold loopOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨hpos, hsz⟩, hanti⟩, hlinks⟩ := h
  have hlink : ∀ l (hl : l < ws.size), linkOK B rad c M (facets.getD l 0)
      (facets.getD (l + 1) 0) ws[l] = true := by
    intro l hl
    have := hlinks l hl
    rwa [Array.getElem?_eq_getElem hl] at this
  have hpt : ∀ l < ws.size, ∃ v, v ∈ P.polar ∧ Pose.phi m w *ᵥ v ∈ P.polar ∧
      B.pR (facets.getD l 0) ⬝ᵥ v = 1 ∧ B.pR (facets.getD (l + 1) 0) ⬝ᵥ v = 1 :=
    fun l hl => linkOK_sound hB hq hlo hrad hy hN hD (hlink l hl)
  have hsize : ∀ l ≤ ws.size, facets.getD l 0 < B.p.size := by
    intro l hl
    rcases Nat.lt_or_ge l ws.size with hl' | hl'
    · obtain ⟨tri, ht⟩ := triangleOf_of_linkOK hB hq hlo hrad hy hN hD (hlink l hl')
      exact (B.triangleOf_spec ht).1
    · obtain ⟨tri, ht⟩ := triangleOf_of_linkOK hB hq hlo hrad hy hN hD
        (hlink (ws.size - 1) (by omega))
      have := (B.triangleOf_spec ht).2.1
      rwa [show ws.size - 1 + 1 = l by omega] at this
  refine hasAntipodalChain_of_links (ws.size - 1) (fun i => B.pR (facets.getD i 0))
    (fun i hi => B.pR_mem_vertices hB (hsize i (by omega))) ?_
    (fun i => if hi : i < ws.size then (hpt i hi).choose else 0) (fun i hi => ?_)
  · rw [show ws.size - 1 + 1 = ws.size by omega]
    unfold BodyTables.isAntipode at hanti
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hanti
    funext j
    simp only [BodyTables.pR, Pi.neg_apply]
    rw [hanti.2 j j.2]
    push_cast
    ring
  · have hi' : i < ws.size := by omega
    simp only [hi', dite_true]
    exact (hpt i hi').choose_spec

end Loop

/-! ## Outside and covered leaves -/

/-- The cube bound of a polynomial shifted to the cell in all six variables bounds it on the
cell. -/
theorem eval_le_upper_shiftAll {c : Cell} {z : ℕ → ℝ} (hz : c.Mem z)
    (hz6 : ∀ i, 6 ≤ i → z i = 0) (p : Poly) :
    p.eval z ≤ (shiftSel (fun _ => true) c p).upper.val := by
  let rad : Array Bool := Array.replicate 6 true
  have hr : ∀ i, rad.getD i false = true ↔ i < 6 := by
    intro i
    by_cases hi : i < 6 <;> simp [rad, Array.getD_eq_getD_getElem?, hi]
  have hrad : ∀ i, 6 ≤ i → rad.getD i false = false := by
    intro i hi
    have := (hr i).not.mpr (by omega)
    simpa using this
  have hloc : c.InLocal rad z := by
    intro i
    refine ⟨fun h => hz i ((hr i).mp h), fun h => ?_⟩
    have hi : 6 ≤ i := by
      by_contra hi
      rw [(hr i).mpr (by omega)] at h
      exact Bool.noConfusion h
    rw [hz6 i hi, abs_zero]
    exact zero_le_one
  obtain ⟨y', hy', hyz⟩ := c.exists_cube rad hrad hloc
  have h1 := Poly.eval_le_upper (shiftSel (fun _ => true) c p) y' (fun i _ => hy' i)
  rw [eval_shiftSel] at h1
  convert h1 using 2
  rw [← hyz]
  funext i
  by_cases hi : i < 6 <;> simp [hi, (hr i).mpr, hr]

variable (D : ChartData) (k : ChartKind)

/-- **An outside leaf**: the chart point's `m` is not in the chamber. -/
theorem outsideOK_sound {c : Cell} (h : outsideOK (lamPolys D k) c = true) {z : ℕ → ℝ}
    (hz : c.Mem z) (hz6 : ∀ i, 6 ≤ i → z i = 0) : D.m k (fun a : Fin 6 => z a) ∉ D.chamber := by
  unfold outsideOK at h
  simp only [List.any_eq_true, List.mem_finRange, true_and, lamPolys_getD] at h
  obtain ⟨j, hj⟩ := h
  have h1 := eval_le_upper_shiftAll hz hz6 (Formula.lamOf D (memo (Formula.mOf D k zVars)) j)
  rw [eval_lamOf] at h1
  intro hm
  have := hm j
  have := (Dy.isNeg_iff _).mp hj
  linarith

/-- **A covered leaf**: the chart point lies in the zone. -/
theorem coveredOK_sound {c : Cell} {zone : Zone} (h : coveredOK D k (lamPolys D k) c zone = true)
    {z : ℕ → ℝ} (hz : c.Mem z) (hz6 : ∀ i, 6 ≤ i → z i = 0) :
    D.InZone zone k (fun a : Fin 6 => z a) := by
  unfold coveredOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, zoneOfL_lamPolys] at h
  refine ⟨h.1, fun p hp => ?_⟩
  have hmem : p (fun a : Fin 6 => z a) ∈
      (Formula.zoneOf D zone k zVars).map (fun q : Poly => q.eval z) := by
    rw [eval_zoneOf]
    exact List.mem_map_of_mem hp
  obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hmem
  rw [← hqz]
  exact (eval_le_upper_shiftAll hz hz6 q).trans ((Dy.isNonpos_iff _).mp (h.2 q hq))

end Nieuwland.HigherDimensions.Check
