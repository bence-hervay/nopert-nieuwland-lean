import HigherDimensions.Modules.Charts.Facts
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# The atlas's root boxes tile every chart's domain

Every point of a zoom chart's domain lies in one of its 1,024 root boxes (the grid of
`zoomBox`), and every point of the polar chart's domain whose mirror is in the chamber lies in one
of its polar root boxes (the dropped cells miss the chamber): `ChartData.exists_root`. The charts of
the atlas are the polar charts and `zoomCharts` (`ChartData.mem_zoomCharts`).
-/

namespace Nieuwland.HigherDimensions.Charts

/-- A point of `[lo, hi]` lies in one of the `n` equal parts. -/
theorem exists_part {lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) {n : ℕ} (hn : 0 < n) :
    ∃ d < n, lo + (hi - lo) * (d / n) ≤ x ∧ x ≤ lo + (hi - lo) * ((d + 1) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · subst h
    exact ⟨0, hn, by simpa using h1, by simpa using h2⟩
  have hhl : 0 < hi - lo := by linarith
  have hne : hi - lo ≠ 0 := hhl.ne'
  set t := (x - lo) / (hi - lo) * n with ht
  have t0 : 0 ≤ t := mul_nonneg (div_nonneg (by linarith) hhl.le) hn'.le
  have tn : t ≤ n := by
    have : (x - lo) / (hi - lo) ≤ 1 := by rw [div_le_one hhl]; linarith
    nlinarith
  set d := min ⌊t⌋₊ (n - 1) with hd
  have hdt : (d : ℝ) ≤ t := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le t0)
  have htd : t ≤ d + 1 := by
    rcases le_total ⌊t⌋₊ (n - 1) with hf | hf
    · rw [hd, min_eq_left hf]; exact (Nat.lt_floor_add_one t).le
    · rw [hd, min_eq_right hf, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
  have key : (hi - lo) * t = (x - lo) * n := by rw [ht]; field_simp
  refine ⟨d, by omega, ?_, ?_⟩
  · have h3 : (hi - lo) * d ≤ (x - lo) * n := by
      rw [← key]; exact mul_le_mul_of_nonneg_left hdt hhl.le
    have : (hi - lo) * (d / n) ≤ x - lo := by rw [mul_div_assoc', div_le_iff₀ hn']; exact h3
    linarith
  · have h3 : (x - lo) * n ≤ (hi - lo) * (d + 1) := by
      rw [← key]; exact mul_le_mul_of_nonneg_left htd hhl.le
    have : x - lo ≤ (hi - lo) * ((d + 1) / n) := by
      rw [mul_div_assoc', le_div_iff₀ hn']; exact h3
    linarith

/-- A point of `[0, R/8]` lies in a cell `[c/8, (c+1)/8]` with `c < R`. -/
theorem exists_cell {R : ℕ} (hR : 0 < R) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ (R : ℝ) / 8) :
    ∃ c < R, (c : ℝ) / 8 ≤ x ∧ x ≤ ((c : ℝ) + 1) / 8 := by
  obtain ⟨c, hc, h2, h3⟩ := exists_part h0 h1 hR
  have hR' : (R : ℝ) ≠ 0 := by positivity
  have e (y : ℝ) : 0 + ((R : ℝ) / 8 - 0) * (y / R) = y / 8 := by
    rw [zero_add, sub_zero, div_mul_div_comm, mul_comm (R : ℝ) y, mul_div_mul_right _ _ hR']
  rw [e] at h2 h3
  exact ⟨c, hc, h2, h3⟩

/-- The integer test of `polarCellMeetsChamber` for one term: `8 W x ≤ W (c + [W > 0])` on the cell
`x ∈ [c/8, (c+1)/8]`. -/
theorem cell_bound (W : ℤ) (c : ℕ) (x : ℝ) (h1 : (c : ℝ) / 8 ≤ x) (h2 : x ≤ ((c : ℝ) + 1) / 8) :
    (W : ℝ) * x * 8 ≤ (W : ℝ) * ((c : ℝ) + if 0 < W then 1 else 0) := by
  split_ifs with hW
  · have : (0 : ℝ) < W := by exact_mod_cast hW
    nlinarith
  · have : (W : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hW
    nlinarith

theorem cell_meets (W0 W1 W2 W3 : ℤ) (c0 c1 c2 : ℕ) (a0 a1 a2 : ℝ)
    (h0 : (c0 : ℝ) / 8 ≤ a0 ∧ a0 ≤ ((c0 : ℝ) + 1) / 8)
    (h1 : (c1 : ℝ) / 8 ≤ a1 ∧ a1 ≤ ((c1 : ℝ) + 1) / 8)
    (h2 : (c2 : ℝ) / 8 ≤ a2 ∧ a2 ≤ ((c2 : ℝ) + 1) / 8)
    (hk : 0 ≤ (W0 : ℝ) + W1 * a0 + W2 * a1 + W3 * a2) :
    0 ≤ 8 * W0 + W1 * ((c0 : ℤ) + if 0 < W1 then 1 else 0) +
      W2 * ((c1 : ℤ) + if 0 < W2 then 1 else 0) + W3 * ((c2 : ℤ) + if 0 < W3 then 1 else 0) := by
  have b0 := cell_bound W1 c0 a0 h0.1 h0.2
  have b1 := cell_bound W2 c1 a1 h1.1 h1.2
  have b2 := cell_bound W3 c2 a2 h2.1 h2.2
  have : (0 : ℝ) ≤ ((8 * W0 + W1 * ((c0 : ℤ) + if 0 < W1 then 1 else 0) +
      W2 * ((c1 : ℤ) + if 0 < W2 then 1 else 0) + W3 * ((c2 : ℤ) + if 0 < W3 then 1 else 0) :
      ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

namespace ChartData

variable (D : ChartData)

theorem mem_zoomCharts_ray {r : Fin 4} {e f : Fin 6} {p : Patch}
    (hp : p ∈ [Patch.near, .far, .cornerNear, .cornerMid]) (hk : edgeHasRay e r = true) :
    ChartKind.ray r e f p ∈ D.zoomCharts :=
  List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <|
    List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_flatMap.mpr
      ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, hk⟩, List.mem_flatMap.mpr
        ⟨p, hp, List.mem_map.mpr ⟨f, List.mem_finRange f, rfl⟩⟩⟩⟩

/-- The zoom charts of the atlas are those of `zoomCharts`. -/
theorem mem_zoomCharts {k : ChartKind} (hk : D.InAtlas k) (hp : ∀ f, k ≠ .polar f) :
    k ∈ D.zoomCharts := by
  rcases k with f | ⟨e, f, p⟩ | ⟨r, e, f, _ | _ | _ | _ | ⟨dir, sigma⟩ | ⟨dir, c⟩⟩
  · exact absurd rfl (hp f)
  · exact List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_flatMap.mpr
        ⟨p, by cases p <;> simp, List.mem_map.mpr ⟨f, List.mem_finRange f, rfl⟩⟩⟩
  · exact D.mem_zoomCharts_ray (by simp) hk
  · exact D.mem_zoomCharts_ray (by simp) hk
  · exact D.mem_zoomCharts_ray (by simp) hk
  · exact D.mem_zoomCharts_ray (by simp) hk
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp (show D.spotOf r e f = some sigma from hk)
    have hsat := List.find?_some hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hsat
    obtain ⟨⟨hr, he⟩, hf⟩ := hsat
    subst hr he
    have hf' : f ∈ s.faces := by simpa using hf
    exact List.mem_append_left _ <| List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨s, List.mem_of_find?_eq_some hs, List.mem_flatMap.mpr
        ⟨dir, List.mem_finRange dir, List.mem_map.mpr ⟨f, hf', rfl⟩⟩⟩
  · have hc : D.cuspOf r e f = some c := hk
    obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.mp hc
    have hsat := List.find?_some hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hsat
    obtain ⟨hr, he⟩ := hsat
    subst hr he
    refine List.mem_append_right _ <| List.mem_flatMap.mpr ⟨s, List.mem_of_find?_eq_some hs,
      List.mem_flatMap.mpr ⟨f, List.mem_finRange f, ?_⟩⟩
    rw [hc]
    exact List.mem_map.mpr ⟨dir, List.mem_finRange dir, rfl⟩

/-! ## Zoom charts -/

theorem zoomBox_lo_toRat (k : ChartKind) (q : ℕ) (i : Fin 6) :
    (((D.zoomBox k q).lo i).toRat : ℝ) = ((D.domain k i).1.toRat : ℝ) +
      (((D.domain k i).2.toRat : ℝ) - (D.domain k i).1.toRat) *
        ((zoomDigit q i : ℝ) / 2 ^ zoomSplitLog i) := by
  simp [zoomBox]

theorem zoomBox_hi_toRat (k : ChartKind) (q : ℕ) (i : Fin 6) :
    (((D.zoomBox k q).hi i).toRat : ℝ) = ((D.domain k i).1.toRat : ℝ) +
      (((D.domain k i).2.toRat : ℝ) - (D.domain k i).1.toRat) *
        (((zoomDigit q i : ℝ) + 1) / 2 ^ zoomSplitLog i) := by
  simp [zoomBox]

/-- The digits of the zoom root box index `q < 1024`. -/
theorem zoomDigit_index (d : Fin 6 → ℕ) (hd : ∀ i, d i < 2 ^ zoomSplitLog i) (i : Fin 6) :
    zoomDigit (d 0 * 256 + d 1 * 64 + d 2 * 16 + d 3 * 4 + d 4 * 2 + d 5) i = d i := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3; have h4 := hd 4
  have h5 := hd 5
  norm_num [zoomSplitLog] at h0 h1 h2 h3 h4 h5
  fin_cases i <;> simp [zoomDigit] <;> omega

/-- Every point of a zoom chart's domain lies in one of its root boxes. -/
theorem exists_zoomRoot {k : ChartKind} (hk : k ∈ D.zoomCharts) {z : ChartPoint}
    (hz : D.InDomain k z) : ∃ j < D.atlasSize, ∃ b, D.atlasRoot j = some (k, b) ∧ b.Mem z := by
  obtain ⟨i, hi, hki⟩ := List.mem_iff_getElem.mp hk
  have hd : ∀ t : Fin 6, ∃ d : ℕ, d < 2 ^ zoomSplitLog t ∧
      ((D.domain k t).1.toRat : ℝ) + (((D.domain k t).2.toRat : ℝ) - (D.domain k t).1.toRat) *
        ((d : ℝ) / ((2 ^ zoomSplitLog t : ℕ) : ℝ)) ≤ z t ∧
      z t ≤ ((D.domain k t).1.toRat : ℝ) + (((D.domain k t).2.toRat : ℝ) - (D.domain k t).1.toRat) *
        (((d : ℝ) + 1) / ((2 ^ zoomSplitLog t : ℕ) : ℝ)) :=
    fun t => exists_part (hz t).1 (hz t).2 (by positivity)
  choose d hdlt hdmem using hd
  set q := d 0 * 256 + d 1 * 64 + d 2 * 16 + d 3 * 4 + d 4 * 2 + d 5 with hq
  have hdq : ∀ t, zoomDigit q t = d t := zoomDigit_index d hdlt
  have hq1024 : q < 1024 := by
    have h0 := hdlt 0; have h1 := hdlt 1; have h2 := hdlt 2; have h3 := hdlt 3
    have h4 := hdlt 4; have h5 := hdlt 5
    norm_num [zoomSplitLog] at h0 h1 h2 h3 h4 h5
    omega
  refine ⟨6 * D.polarRootsPerFace + (1024 * i + q), ?_, D.zoomBox k q, ?_, ?_⟩
  · simp only [atlasSize]; omega
  · simp only [atlasRoot, show ¬ (6 * D.polarRootsPerFace + (1024 * i + q) <
      6 * D.polarRootsPerFace) by omega, Nat.add_sub_cancel_left]
    rw [show (1024 * i + q) / 1024 = i by omega, show (1024 * i + q) % 1024 = q by omega,
      List.getElem?_eq_getElem hi, hki]
    rfl
  · intro t
    rw [zoomBox_lo_toRat, zoomBox_hi_toRat, hdq]
    have := hdmem t
    push_cast at this
    exact this

/-! ## The polar chart -/

/-- The polar cell of a point `(a, b, c)` of the chamber meets the chamber. -/
theorem polarCellMeetsChamber_of_mem {c0 c1 c2 : ℕ} {a0 a1 a2 : ℝ}
    (h0 : (c0 : ℝ) / 8 ≤ a0 ∧ a0 ≤ ((c0 : ℝ) + 1) / 8)
    (h1 : (c1 : ℝ) / 8 ≤ a1 ∧ a1 ≤ ((c1 : ℝ) + 1) / 8)
    (h2 : (c2 : ℝ) / 8 ≤ a2 ∧ a2 ≤ ((c2 : ℝ) + 1) / 8)
    (hm : ![1, a0, a1, a2] ∈ D.chamber) : D.polarCellMeetsChamber (cell3 c0 c1 c2) = true := by
  simp only [polarCellMeetsChamber, List.all_eq_true, decide_eq_true_eq]
  intro k _
  have hk : 0 ≤ (D.weights k 0 : ℝ) + D.weights k 1 * a0 + D.weights k 2 * a1 +
      D.weights k 3 * a2 := by
    have := hm k
    simp only [lam, Fin.sum_univ_four] at this
    simpa using this
  exact cell_meets _ _ _ _ c0 c1 c2 a0 a1 a2 h0 h1 h2 hk

theorem mem_polarCells {c0 c1 c2 : ℕ} (h0 : c0 < D.polarRange 0) (h1 : c1 < D.polarRange 1)
    (h2 : c2 < D.polarRange 2) (hc : D.polarCellMeetsChamber (cell3 c0 c1 c2) = true) :
    cell3 c0 c1 c2 ∈ D.polarCells := by
  simp only [polarCells, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨c0, h0, c1, h1, c2, h2, by simp [hc]⟩

/-- Every point of the polar chart's domain whose mirror is in the chamber lies in one of its root
boxes. -/
theorem exists_polarRoot (hD : D.Valid) {f : Fin 6} {z : ChartPoint}
    (hz : D.InDomain (.polar f) z) (hm : D.m (.polar f) z ∈ D.chamber) :
    ∃ j < D.atlasSize, ∃ b, D.atlasRoot j = some (.polar f, b) ∧ b.Mem z := by
  rw [D.inDomain_polar] at hz
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ⟨hc0, hc1⟩, ⟨hs0, hs1⟩, ⟨hv0, hv1⟩, ⟨hw0, hw1⟩⟩ := hz
  obtain ⟨c0, hc0R, hc0'⟩ := exists_cell (hD.polarRange_pos 0) ha0 ha1
  obtain ⟨c1, hc1R, hc1'⟩ := exists_cell (hD.polarRange_pos 1) hb0 hb1
  obtain ⟨c2, hc2R, hc2'⟩ := exists_cell (hD.polarRange_pos 2) hc0 hc1
  have hmeets := D.polarCellMeetsChamber_of_mem hc0' hc1' hc2' hm
  obtain ⟨p, hp, hpc⟩ := List.mem_iff_getElem.mp (D.mem_polarCells hc0R hc1R hc2R hmeets)
  obtain ⟨i3, hi3, hs⟩ := exists_part hs0 hs1 (n := 8) (by norm_num)
  obtain ⟨i4, hi4, hv⟩ := exists_part hv0 hv1 (n := 2) (by norm_num)
  obtain ⟨i5, hi5, hw⟩ := exists_part hw0 hw1 (n := 2) (by norm_num)
  norm_num at hs hv hw
  set P := D.polarRootsPerFace with hP
  set q := 32 * p + 4 * i3 + 2 * i4 + i5 with hq
  have hqP : q < P := by simp only [hP, polarRootsPerFace]; omega
  have hf := f.isLt
  have hfP : (f.val + 1) * P ≤ 6 * P := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hf)
  rw [Nat.add_mul, Nat.one_mul] at hfP
  have hlt : f.val * P + q < 6 * P := by omega
  refine ⟨f.val * P + q, ?_, D.polarBox q, ?_, ?_⟩
  · simp only [atlasSize, ← hP]; omega
  · have hdiv : (f.val * P + q) / P = f.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hqP, zero_add]
    have hmod : (f.val * P + q) % P = q := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqP]
    have hf6 : Fin.ofNat 6 f.val = f := Fin.ext (Nat.mod_eq_of_lt hf)
    simp only [atlasRoot, ← hP, hlt, ↓reduceIte, hdiv, hmod, hf6]
  · have hcell : D.polarCells.getD (q / 32) (fun _ => 0) = cell3 c0 c1 c2 := by
      rw [show q / 32 = p by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
        Option.getD_some, hpc]
    have e3 : q % 32 / 4 = i3 := by omega
    have e4 : q % 4 / 2 = i4 := by omega
    have e5 : q % 2 = i5 := by omega
    intro t
    simp only [polarBox, hcell]
    fin_cases t <;> norm_num [cell3, e3, e4, e5] <;> constructor <;> linarith

/-- **Tiling.** Every point of the domain of a chart of the atlas (of the polar chart: with its
mirror in the chamber) lies in a root box of that chart. -/
theorem exists_root (hD : D.Valid) {k : ChartKind} (hk : D.InAtlas k) {z : ChartPoint}
    (hz : D.InDomain k z) (hm : D.m k z ∈ D.chamber) :
    ∃ j < D.atlasSize, ∃ b, D.atlasRoot j = some (k, b) ∧ b.Mem z := by
  by_cases hp : ∃ f, k = .polar f
  · obtain ⟨f, rfl⟩ := hp
    exact D.exists_polarRoot hD hz hm
  · push Not at hp
    exact D.exists_zoomRoot (D.mem_zoomCharts hk hp) hz

end ChartData

end Nieuwland.HigherDimensions.Charts
