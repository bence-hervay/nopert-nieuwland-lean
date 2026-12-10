import HigherDimensions.Modules.Check.Code.Leaf
import HigherDimensions.Modules.Arith.Lemmas

/-!
# Cells, local coordinates and the transport of polynomials down the tree

A cell's polynomials are the chart's global ones in local coordinates `y`: every non-radius
variable `i` is `z_i = mid_i + half_i y_i` (`y_i ∈ [-1, 1]` on the cell), a radius variable stays
`z_r = y_r ∈ [lo_r, hi_r]` (`Cell.glob`). A map `T` of polynomials *localizes* to a cell if
`(T p)(y) = p (glob y)` for every `p` (`Localizes`); the root's shift does
(`localizes_shiftSel`), and a halving keeps it for the halves (`Localizes.lower`, `.upper`).
Every point of a cell has local coordinates in the cell (`exists_local`).
-/

namespace Nieuwland.HigherDimensions.Check

open Arith Charts

/-! ## Shifts of several variables -/

/-- `shiftSel` replaces every selected variable `i < 6` by `mid_i + half_i z_i`. -/
theorem eval_shiftSel (sel : ℕ → Bool) (c : Cell) (p : Poly) (y : ℕ → ℝ) :
    (shiftSel sel c p).eval y = p.eval fun i =>
      if i < 6 ∧ sel i = true then (c.mid i).val + (c.half i).val * y i else y i := by
  unfold shiftSel
  refine fold_invariant (fun n q => ∀ y, q.eval y = p.eval fun i =>
      if i < n ∧ sel i = true then (c.mid i).val + (c.half i).val * y i else y i) 6 _ p
    (fun y => by simp) (fun i hi q hq y => ?_) y
  by_cases hs : sel i = true
  · simp only [hs, ↓reduceIte]
    rw [Poly.eval_shiftVar, hq]
    congr 1
    funext j
    rcases lt_trichotomy j i with h | h | h
    · simp [Function.update, h.ne, h, Nat.lt_succ_of_lt h]
    · subst h
      simp [Function.update, hs]
    · simp [Function.update, h.ne', not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h)]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rw [hq]
    congr 1
    funext j
    rcases lt_trichotomy j i with h | h | h
    · simp [h, Nat.lt_succ_of_lt h]
    · subst h
      simp [hs]
    · simp [not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h)]

/-! ## Cells -/

namespace Cell

variable (c : Cell)

theorem val_mid (i : ℕ) : (c.mid i).val = ((c.lo.getD i 0).val + (c.hi.getD i 0).val) / 2 := by
  simp [mid, zpow_neg]
  ring

theorem val_half (i : ℕ) : (c.half i).val = ((c.hi.getD i 0).val - (c.lo.getD i 0).val) / 2 := by
  simp [half, zpow_neg]
  ring

/-- The chart point at local coordinates `y`. -/
noncomputable def glob (rad : Array Bool) (y : ℕ → ℝ) : ℕ → ℝ := fun i =>
  if i < 6 ∧ (!rad.getD i false) = true then (c.mid i).val + (c.half i).val * y i else y i

/-- `y` lies in the cell in local coordinates: non-radius variables in `[-1, 1]`, a radius
variable between the cell's bounds. -/
def InLocal (rad : Array Bool) (y : ℕ → ℝ) : Prop :=
  ∀ i, (rad.getD i false = true → (c.lo.getD i 0).val ≤ y i ∧ y i ≤ (c.hi.getD i 0).val) ∧
    (rad.getD i false = false → |y i| ≤ 1)

/-- A chart point lies in the cell. -/
def Mem (z : ℕ → ℝ) : Prop :=
  ∀ i < 6, (c.lo.getD i 0).val ≤ z i ∧ z i ≤ (c.hi.getD i 0).val

/-- **Local coordinates**: a point of the cell (zero beyond the six variables) is the chart point
of local coordinates in the cell. -/
theorem exists_local (rad : Array Bool) (hrad : ∀ i, 6 ≤ i → rad.getD i false = false)
    {z : ℕ → ℝ} (hz : c.Mem z) (hz6 : ∀ i, 6 ≤ i → z i = 0) :
    ∃ y, c.InLocal rad y ∧ c.glob rad y = z := by
  classical
  let y : ℕ → ℝ := fun i =>
    if i < 6 ∧ rad.getD i false = false then
      (if (c.half i).val = 0 then 0 else (z i - (c.mid i).val) / (c.half i).val)
    else z i
  refine ⟨y, fun i => ⟨fun hr => ?_, fun hr => ?_⟩, ?_⟩
  · have hi : i < 6 := by
      by_contra h
      rw [hrad i (not_lt.mp h)] at hr
      exact Bool.false_ne_true hr
    have hy : y i = z i := by
      simp only [y, hr, Bool.true_eq_false, and_false, ↓reduceIte]
    rw [hy]
    exact hz i hi
  · by_cases hi : i < 6
    · obtain ⟨h1, h2⟩ := hz i hi
      have hy : y i = if (c.half i).val = 0 then 0 else (z i - (c.mid i).val) / (c.half i).val := by
        simp only [y, hi, hr, and_self, ↓reduceIte]
      rw [hy]
      split_ifs with h0
      · simp
      · have hpos : 0 < (c.half i).val := by
          rcases (show 0 ≤ (c.half i).val by rw [val_half]; linarith).eq_or_lt with h | h
          · exact absurd h.symm h0
          · exact h
        rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_sub_le_iff]
        rw [val_mid, val_half]
        constructor <;> linarith
    · have hy : y i = z i := by simp only [y, hi, false_and, ↓reduceIte]
      rw [hy, hz6 i (not_lt.mp hi)]
      simp
  · funext i
    by_cases hi : i < 6
    · by_cases hr : rad.getD i false = true
      · simp only [glob, y, hr, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, and_false,
          ↓reduceIte]
      · have hr' : rad.getD i false = false := by simpa using hr
        simp only [glob, y, hr', hi, Bool.not_false, and_self, ↓reduceIte]
        split_ifs with h0
        · obtain ⟨h1, h2⟩ := hz i hi
          rw [val_half] at h0
          rw [val_mid, mul_zero, add_zero]
          linarith
        · have h : (c.half i).val * ((z i - (c.mid i).val) / (c.half i).val) =
              z i - (c.mid i).val := by
            field_simp
          linarith
    · simp only [glob, y, hi, false_and, ↓reduceIte]

end Cell

/-! ## Localizing maps -/

/-- `T` takes a global polynomial to its local form on the cell `c`. -/
def Localizes (rad : Array Bool) (c : Cell) (T : Poly → Poly) : Prop :=
  ∀ p y, (T p).eval y = p.eval (c.glob rad y)

/-- The root's shift localizes. -/
theorem localizes_shiftSel (rad : Array Bool) (c : Cell) :
    Localizes rad c (shiftSel (fun i => !rad.getD i false) c) := by
  intro p y
  rw [eval_shiftSel]
  rfl

namespace Cell

variable (c : Cell)

theorem lower_lo (i j : ℕ) : (c.lower i).lo.getD j 0 = c.lo.getD j 0 := rfl

theorem lower_hi (i j : ℕ) (hi : i < c.hi.size) :
    (c.lower i).hi.getD j 0 = if j = i then c.mid i else c.hi.getD j 0 := by
  change (c.hi.set! i (c.mid i)).getD j 0 = _
  by_cases h : j = i
  · subst h
    simp [Array.getD_eq_getD_getElem?, hi]
  · simp [Array.getD_eq_getD_getElem?, h, Ne.symm h]

theorem upper_hi (i j : ℕ) : (c.upper i).hi.getD j 0 = c.hi.getD j 0 := rfl

theorem upper_lo (i j : ℕ) (hi : i < c.lo.size) :
    (c.upper i).lo.getD j 0 = if j = i then c.mid i else c.lo.getD j 0 := by
  change (c.lo.set! i (c.mid i)).getD j 0 = _
  by_cases h : j = i
  · subst h
    simp [Array.getD_eq_getD_getElem?, hi]
  · simp [Array.getD_eq_getD_getElem?, h, Ne.symm h]

end Cell

theorem Maps.map_map (M : Maps) (f g : Poly → Poly) : (M.map f).map g = M.map (g ∘ f) := by
  rcases M with ⟨n, d, normals, corr⟩
  simp [Maps.map, Array.map_map, Function.comp_def]

namespace Cell

variable (c : Cell)

/-- The bound arrays have six entries. -/
def Sized : Prop := c.lo.size = 6 ∧ c.hi.size = 6

theorem Sized.lower {c : Cell} (hc : c.Sized) (i : ℕ) : (c.lower i).Sized :=
  ⟨hc.1, by change (c.hi.set! i (c.mid i)).size = 6; simpa using hc.2⟩

theorem Sized.upper {c : Cell} (hc : c.Sized) (i : ℕ) : (c.upper i).Sized :=
  ⟨by change (c.lo.set! i (c.mid i)).size = 6; simpa using hc.1, hc.2⟩

/-- The radius variables' lower bounds are nonnegative. -/
def RadLoNonneg (rad : Array Bool) : Prop :=
  ∀ i, rad.getD i false = true → 0 ≤ (c.lo.getD i 0).val

theorem mid_ge_lo {c : Cell} {z : ℕ → ℝ} (hz : c.Mem z) {i : ℕ} (hi : i < 6) :
    (c.lo.getD i 0).val ≤ (c.mid i).val := by
  obtain ⟨h1, h2⟩ := hz i hi
  rw [val_mid]; linarith

theorem RadLoNonneg.lower {c : Cell} {rad : Array Bool} (h : c.RadLoNonneg rad) (i : ℕ) :
    (c.lower i).RadLoNonneg rad := h

theorem RadLoNonneg.upper {c : Cell} {rad : Array Bool} (h : c.RadLoNonneg rad) (hc : c.Sized)
    {z : ℕ → ℝ} (hz : c.Mem z) {i : ℕ} (hi : i < 6) : (c.upper i).RadLoNonneg rad := by
  intro j hj
  rw [upper_lo c i j (by rw [hc.1]; exact hi)]
  split_ifs with h'
  · subst h'
    exact (h j hj).trans (mid_ge_lo hz hi)
  · exact h j hj

/-- A point of a cell lies in its lower or its upper half. -/
theorem mem_lower_or_upper {c : Cell} (hc : c.Sized) {z : ℕ → ℝ} (hz : c.Mem z) {i : ℕ}
    (hi : i < 6) : (c.lower i).Mem z ∨ (c.upper i).Mem z := by
  by_cases h : z i ≤ (c.mid i).val
  · left
    intro j hj
    rw [lower_lo, lower_hi c i j (by rw [hc.2]; exact hi)]
    split_ifs with h'
    · subst h'; exact ⟨(hz j hj).1, h⟩
    · exact hz j hj
  · right
    intro j hj
    rw [upper_hi, upper_lo c i j (by rw [hc.1]; exact hi)]
    split_ifs with h'
    · subst h'; exact ⟨(not_le.mp h).le, (hz j hj).2⟩
    · exact hz j hj

end Cell

/-- **Halving a shifted variable** keeps the localization (lower half). -/
theorem Localizes.lower {rad : Array Bool} {c : Cell} {T : Poly → Poly} (hT : Localizes rad c T)
    (hc : c.Sized) {i : ℕ} (hi : i < 6) (hr : rad.getD i false = false) :
    Localizes rad (c.lower i) fun p => (T p).halfShift i false := by
  intro p y
  rw [Poly.eval_halfShift, hT]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Cell.glob, Function.update_self, hi, hr, Bool.not_false, and_self, ↓reduceIte]
    rw [Cell.val_mid, Cell.val_half, Cell.val_mid, Cell.val_half, Cell.lower_lo,
      Cell.lower_hi c j j (by rw [hc.2]; exact hi)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Cell.val_mid]
    ring
  · simp only [Cell.glob, Function.update_of_ne hj]
    rw [Cell.val_mid, Cell.val_half, Cell.val_mid, Cell.val_half, Cell.lower_lo,
      Cell.lower_hi c i j (by rw [hc.2]; exact hi)]
    simp only [hj, ↓reduceIte]

/-- **Halving a shifted variable** keeps the localization (upper half). -/
theorem Localizes.upper {rad : Array Bool} {c : Cell} {T : Poly → Poly} (hT : Localizes rad c T)
    (hc : c.Sized) {i : ℕ} (hi : i < 6) (hr : rad.getD i false = false) :
    Localizes rad (c.upper i) fun p => (T p).halfShift i true := by
  intro p y
  rw [Poly.eval_halfShift, hT]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Cell.glob, Function.update_self, hi, hr, Bool.not_false, and_self, ↓reduceIte]
    rw [Cell.val_mid, Cell.val_half, Cell.val_mid, Cell.val_half, Cell.upper_hi,
      Cell.upper_lo c j j (by rw [hc.1]; exact hi)]
    simp only [↓reduceIte]
    rw [Cell.val_mid]
    ring
  · simp only [Cell.glob, Function.update_of_ne hj]
    rw [Cell.val_mid, Cell.val_half, Cell.val_mid, Cell.val_half, Cell.upper_hi,
      Cell.upper_lo c i j (by rw [hc.1]; exact hi)]
    simp only [hj, ↓reduceIte]

/-- Halving a radius variable leaves the localization as it is. -/
theorem Localizes.lower_rad {rad : Array Bool} {c : Cell} {T : Poly → Poly}
    (hT : Localizes rad c T) (hc : c.Sized) {i : ℕ} (hi : i < 6) (hr : rad.getD i false = true) :
    Localizes rad (c.lower i) T := by
  intro p y
  rw [hT]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [Cell.glob, hr]
  · simp only [Cell.glob]
    rw [Cell.val_mid, Cell.val_half, Cell.val_mid, Cell.val_half, Cell.lower_lo,
      Cell.lower_hi c i j (by rw [hc.2]; exact hi)]
    simp only [hj, ↓reduceIte]

theorem Localizes.upper_rad {rad : Array Bool} {c : Cell} {T : Poly → Poly}
    (hT : Localizes rad c T) (hc : c.Sized) {i : ℕ} (hi : i < 6) (hr : rad.getD i false = true) :
    Localizes rad (c.upper i) T := by
  intro p y
  rw [hT]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [Cell.glob, hr]
  · simp only [Cell.glob]
    rw [Cell.val_mid, Cell.val_half, Cell.val_mid, Cell.val_half, Cell.upper_hi,
      Cell.upper_lo c i j (by rw [hc.1]; exact hi)]
    simp only [hj, ↓reduceIte]

/-! ## The walk -/

/-- **The walk's soundness**, given the leaves': every point of the cell (zero beyond the six
variables) satisfies `Claim`. -/
theorem walk_sound (B : BodyTables) (D : ChartData) (k : ChartKind) (lam : Array Poly)
    (rad : Array Bool) (G : Maps) (Claim : (ℕ → ℝ) → Prop)
    (hleaf : ∀ c T pf, c.Sized → c.RadLoNonneg rad → Localizes rad c T →
      leafOK B D k lam rad c (G.map T) pf = true → ∀ z, c.Mem z → (∀ i, 6 ≤ i → z i = 0) →
        Claim z) :
    ∀ t c T, c.Sized → c.RadLoNonneg rad → Localizes rad c T →
      walk B D k lam rad t c (G.map T) = true → ∀ z, c.Mem z → (∀ i, 6 ≤ i → z i = 0) → Claim z
  | .leaf pf, c, T, hc, hlo, hT, h, z, hz, hz6 => hleaf c T pf hc hlo hT h z hz hz6
  | .split i lo hi, c, T, hc, hlo, hT, h, z, hz, hz6 => by
    simp only [walk, Bool.and_eq_true] at h
    by_cases hr : rad.getD i false = true
    · simp only [hr, ↓reduceIte] at h
      rcases Cell.mem_lower_or_upper hc hz i.2 with hz' | hz'
      · exact walk_sound B D k lam rad G Claim hleaf lo _ T (hc.lower i) (hlo.lower i)
          (hT.lower_rad hc i.2 hr) h.1 z hz' hz6
      · exact walk_sound B D k lam rad G Claim hleaf hi _ T (hc.upper i) (hlo.upper hc hz i.2)
          (hT.upper_rad hc i.2 hr) h.2 z hz' hz6
    · have hr' : rad.getD i false = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, ↓reduceIte, Maps.map_map] at h
      rcases Cell.mem_lower_or_upper hc hz i.2 with hz' | hz'
      · exact walk_sound B D k lam rad G Claim hleaf lo _ _ (hc.lower i) (hlo.lower i)
          (hT.lower hc i.2 hr') h.1 z hz' hz6
      · exact walk_sound B D k lam rad G Claim hleaf hi _ _ (hc.upper i) (hlo.upper hc hz i.2)
          (hT.upper hc i.2 hr') h.2 z hz' hz6

end Nieuwland.HigherDimensions.Check
