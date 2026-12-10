import HigherDimensions.Modules.Check.Leaves
import HigherDimensions.Modules.Pose.SymmetryTable
import HigherDimensions.Modules.Charts.Claim

/-!
# The check of a root is sound

- `traceOK_sound`: a trace leaf gives a proper symmetry `g` of `P` with `tr Φ < tr (Φ g)` where
  the radius variables are positive (`eval_traceSum`: the checked polynomial is
  `tr (N g) - tr N`);
- `leafOK_sound`: every checked leaf gives the leaf claim at every point of its cell;
- `checkRoot_sound`: a checked root gives the leaf claim at every point of its box (the tree's
  leaves cover it, `walk_sound`).
-/

namespace Nieuwland.HigherDimensions.Check

open Arith Charts Matrix

theorem range16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

/-- **The trace polynomial** is `tr (N g) - tr N`. -/
theorem eval_traceSum (M : Maps) (s : Array Int) (e : ℕ) (y : ℕ → ℝ) :
    (traceSum M s e).eval y = (M.numAt y * rowMatrix e s).trace - (M.numAt y).trace := by
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [traceSum, eval_lin, range16, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, Maps.numAt,
    rowMatrix, ent, Matrix.of_apply, h0, h1, h2, h3]
  norm_num [Dy.val, zpow_neg, zpow_natCast]
  field_simp
  ring

section Trace

variable {P : Polytope 4} {B : BodyTables} {rad : Array Bool} {c : Cell} {M : Maps}
  {y : ℕ → ℝ} {m : Fin 4 → ℝ} {w : Fin 3 → ℝ}

/-- **A checked trace leaf** gives a proper symmetry increasing the trace. -/
theorem traceOK_sound (hB : B.ListsVertices P) (hlo : c.RadLoNonneg rad)
    (hrad : ∀ i, 6 ≤ i → rad.getD i false = false) (hy : c.InLocal rad y)
    (hpos : ∀ i, rad.getD i false = true → 0 < y i)
    (hN : M.numAt y = Matrix.of (Formula.phiNum m w)) {g : ℕ}
    (h : traceOK B rad c M g = true) :
    ∃ G, P.IsSymmetry G ∧ G.det = 1 ∧ (Pose.phi m w).trace < (Pose.phi m w * G).trace := by
  unfold traceOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hok, hdet⟩, hneg⟩ := h
  refine ⟨B.symR g, BodyTables.isSymmetry_symR hB hok, ?_, ?_⟩
  · rw [BodyTables.det_symR, hdet]
    push_cast
    exact div_self (by positivity)
  · apply Formula.trace_lt
    have := pos_of_negOn_divideOut hlo hrad hneg hy hpos
    rw [eval_traceSum, hN] at this
    exact this

end Trace

/-! ## Leaves and roots -/

theorem radOf_ge (k : ChartKind) {i : ℕ} (hi : 6 ≤ i) : (radOf k).getD i false = false := by
  simp [radOf, Array.getD_eq_getD_getElem?, not_lt.mpr hi]

theorem radOf_true {k : ChartKind} {i : ℕ} (h : (radOf k).getD i false = true) :
    ∃ hi : i < 6, (⟨i, hi⟩ : Fin 6) ∈ k.radius := by
  by_cases hi : i < 6
  · refine ⟨hi, ?_⟩
    simpa [radOf, Array.getD_eq_getD_getElem?, hi] using h
  · rw [radOf_ge k (not_lt.mp hi)] at h
    exact absurd h Bool.false_ne_true

theorem getD_map_of_lt (a : Array Poly) (T : Poly → Poly) {e : ℕ} (he : e < a.size) :
    (a.map T).getD e 0 = T (a.getD e 0) := by
  simp [Array.getD_eq_getD_getElem?, he]

variable {P : Polytope 4} {B : BodyTables} (D : ChartData) (Tn : NormalTables)

/-- The local maps at `y` evaluate to the pose's numerator and denominator at the chart point
`glob y`. -/
theorem numAt_map {k : ChartKind} {rad : Array Bool} {c : Cell} {T : Poly → Poly}
    (hT : Localizes rad c T) (y : ℕ → ℝ) :
    ((globalMaps D Tn k).map T).numAt y = Matrix.of (Formula.phiNum
      (D.m k fun a : Fin 6 => c.glob rad y a) (k.w fun a : Fin 6 => c.glob rad y a)) := by
  ext i j
  have he : 4 * (i : ℕ) + j < (globalMaps D Tn k).n.size := by
    simp [globalMaps]; omega
  simp only [Maps.numAt, Maps.map, Matrix.of_apply]
  rw [getD_map_of_lt _ _ he, hT, globalMaps_n]

theorem d_map {k : ChartKind} {rad : Array Bool} {c : Cell} {T : Poly → Poly}
    (hT : Localizes rad c T) (y : ℕ → ℝ) :
    ((globalMaps D Tn k).map T).d.eval y = Formula.phiDen
      (D.m k fun a : Fin 6 => c.glob rad y a) (k.w fun a : Fin 6 => c.glob rad y a) := by
  simp only [Maps.map]
  rw [hT, globalMaps_d]

/-- **A checked leaf** gives the leaf claim at every point of its cell. -/
theorem leafOK_sound (hB : B.ListsVertices P) (hq : B.qInPolar = true) {k : ChartKind}
    {c : Cell} {T : Poly → Poly} {pf : LeafProof Zone} (hlo : c.RadLoNonneg (radOf k))
    (hT : Localizes (radOf k) c T)
    (h : leafOK B D k (lamPolys D k) (radOf k) c ((globalMaps D Tn k).map T) pf = true)
    {z : ℕ → ℝ}
    (hz : c.Mem z) (hz6 : ∀ i, 6 ≤ i → z i = 0) : LeafClaim P D k fun a : Fin 6 => z a := by
  obtain ⟨y, hy, rfl⟩ := c.exists_local (radOf k) (fun i hi => radOf_ge k hi) hz hz6
  have hrad : ∀ i, 6 ≤ i → (radOf k).getD i false = false := fun i hi => radOf_ge k hi
  cases pf with
  | loop facets ws =>
    exact Or.inl (loopOK_sound hB hq hlo hrad hy (numAt_map D Tn hT y) (d_map D Tn hT y) h)
  | trace g =>
    refine Or.inr (Or.inl fun hr => ?_)
    refine traceOK_sound hB hlo hrad hy (fun i hi => ?_) (numAt_map D Tn hT y) h
    obtain ⟨hi6, hmem⟩ := radOf_true hi
    have := hr _ hmem
    simpa [Cell.glob, hi] using this
  | outside => exact Or.inr (Or.inr (Or.inl (outsideOK_sound D k h hz hz6)))
  | covered zone => exact Or.inr (Or.inr (Or.inr ⟨zone, coveredOK_sound D k h hz hz6⟩))

/-- **The check of a root from its chart kind's data is sound** (`K` the kind's global data). -/
theorem checkRootK_sound (hB : B.ListsVertices P) (hq : B.qInPolar = true) {k : ChartKind}
    {K : KindData} (hK : K = kindData D Tn k) {b : Box} {t : Tree Zone}
    (h : checkRootK B D K k b t = true) : ∀ z, b.Mem z → LeafClaim P D k z := by
  intro z hz
  subst hK
  unfold checkRootK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨hlo, hwalk⟩ := h
  have hc : (Cell.ofBox b).Sized := by simp [Cell.Sized, Cell.ofBox]
  have hlo' : (Cell.ofBox b).RadLoNonneg (radOf k) := by
    intro i hi
    obtain ⟨hi6, -⟩ := radOf_true hi
    rcases hlo i hi6 with h0 | h0
    · rw [hi] at h0
      exact Bool.noConfusion h0
    · exact val_nonneg_of_man h0
  have := walk_sound B D k (lamPolys D k) (radOf k) (globalMaps D Tn k)
    (fun z => LeafClaim P D k fun a : Fin 6 => z a)
    (fun c T pf _ hlo hT hl z hz hz6 => leafOK_sound D Tn hB hq hlo hT hl hz hz6)
    t (Cell.ofBox b) _ hc hlo' (localizes_shiftSel (radOf k) (Cell.ofBox b)) hwalk (ext z)
    (mem_ofBox hz) (fun i hi => ext_ge z hi)
  simpa using this

/-- **The check of a root from its global maps is sound** (`G` the chart kind's global maps). -/
theorem checkRootWith_sound (hB : B.ListsVertices P) (hq : B.qInPolar = true) {k : ChartKind}
    {G : Maps} (hG : G = globalMaps D Tn k) {b : Box} {t : Tree Zone}
    (h : checkRootWith B D G k b t = true) : ∀ z, b.Mem z → LeafClaim P D k z :=
  checkRootK_sound D Tn hB hq (by subst hG; rfl) h

/-- **The check of a root is sound**: a checked root gives the leaf claim at every point of its
box. -/
theorem checkRoot_sound (hB : B.ListsVertices P) (hq : B.qInPolar = true) {k : ChartKind}
    {b : Box} {t : Tree Zone} (h : checkRoot B D Tn k b t = true) :
    ∀ z, b.Mem z → LeafClaim P D k z :=
  checkRootK_sound D Tn hB hq rfl h

/-- A cache of global data gives the global data. -/
theorem cachedKind_kindCache (ks : List ChartKind) (k : ChartKind) :
    cachedKind D Tn (kindCache D Tn ks) k = kindData D Tn k := by
  unfold cachedKind
  split
  · rename_i e he
    have hk := Array.find?_some he
    obtain ⟨a, -, rfl⟩ := by simpa [kindCache] using Array.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hk
    subst hk
    rfl
  · rfl

/-- A cache of global maps gives the global maps. -/
theorem cachedMaps_mapsCache (ks : List ChartKind) (k : ChartKind) :
    cachedMaps D Tn (mapsCache D Tn ks) k = globalMaps D Tn k := by
  unfold cachedMaps
  split
  · rename_i e he
    have hk := Array.find?_some he
    obtain ⟨a, -, rfl⟩ := by simpa [mapsCache] using Array.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hk
    subst hk
    rfl
  · rfl

end Nieuwland.HigherDimensions.Check
