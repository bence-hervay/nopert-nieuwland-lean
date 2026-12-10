import HigherDimensions.Modules.Charts.Handover.Basic

/-!
# The spot zones

Near a spot curve (`r = φ₁ = 0`, `σ = sigma / 4`, `v = 0`, `φ₂` free) a point `p` of a ray's near
chart has the offsets `o = (r, φ₁, ·, σ - sigma/4, v₁, v₂)` (`spotOffset`). In the spot zone they
are at most `1/32` in size. Let `ρ = |o_j|` be the largest, at slot `j ≠ 2`, and `dir` the direction
of `spotDirs` with slot `j` and the sign of `o_j` (`exists_spotDir`). The spot chart
`(r, e, f, spot dir sigma)` at `spotPoint` (`ρ` in slot `j`, `φ₂` in slot 2, `o_i / ρ` elsewhere)
lies in its domain (`inDomain_spotPoint`) and its blow-up gives back `p`
(`spotSubs_spotPoint`), so it has the same `m` and `w`. The source is the near chart itself, or the
corner-mid chart read in near coordinates (`φ₁ = σ τ`).
-/

namespace Nieuwland.HigherDimensions.Charts

/-- The offsets of a near-chart point `p` from the spot centre `(0, 0, ·, sigma / 4, 0, 0)`. -/
noncomputable def spotOffset (sigma : ℕ) (p : ChartPoint) (i : Fin 6) : ℝ :=
  p i - if i = 3 then (sigma : ℝ) / 4 else 0

/-- The spot chart's point for the near point `p`, the direction `dir` and the radius `ρ`. -/
noncomputable def spotPoint (dir : Fin 8) (sigma : ℕ) (p : ChartPoint) (ρ : ℝ) : ChartPoint :=
  fun i => if i = (spotDirs dir).1 then ρ else if i = 2 then p 2 else spotOffset sigma p i / ρ

theorem spotDirs_fst_ne_two (dir : Fin 8) : (spotDirs dir).1 ≠ 2 := by
  fin_cases dir <;> decide

/-- **The spot blow-up gives back the near point.** -/
theorem spotSubs_spotPoint {dir : Fin 8} {sigma : ℕ} {p : ChartPoint} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hk : ((spotDirs dir).2 : ℝ) * ρ = spotOffset sigma p (spotDirs dir).1) :
    spotSubs dir sigma (spotPoint dir sigma p ρ) = p := by
  funext i
  have hk2 := spotDirs_fst_ne_two dir
  by_cases h2 : i = 2
  · subst h2
    simp [spotSubs, spotPoint, hk2.symm]
  by_cases hik : i = (spotDirs dir).1
  · subst hik
    simp only [spotSubs, spotPoint, h2, hk, ↓reduceIte]
    simp only [spotOffset]
    ring
  · simp only [spotSubs, spotPoint, h2, hik, ↓reduceIte]
    rw [mul_div_cancel₀ _ hρ, spotOffset]
    ring

/-- The spot chart's point lies in its domain: `ρ ≤ 1/32`, the offsets at most `ρ` in size (and
`r, φ₁ ≥ 0`), `φ₂ ∈ [0, 1]`. -/
theorem ChartData.inDomain_spotPoint (D : ChartData) {r : Fin 4} {e f : Fin 6} {dir : Fin 8}
    {sigma : ℕ} {p : ChartPoint} {ρ : ℝ} (hρ : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (h01 : ∀ j : Fin 6, j.val ≤ 1 → 0 ≤ spotOffset sigma p j)
    (hle : ∀ j : Fin 6, j ≠ 2 → |spotOffset sigma p j| ≤ ρ) (h2 : 0 ≤ p 2 ∧ p 2 ≤ 1) :
    D.InDomain (.ray r e f (.spot dir sigma)) (spotPoint dir sigma p ρ) := by
  rw [D.inDomain_ray_spot]
  intro i
  by_cases hik : i = (spotDirs dir).1
  · subst hik
    simpa [spotPoint] using And.intro hρ.le hρ32
  · simp only [hik, ↓reduceIte]
    by_cases hi2 : i = 2
    · subst hi2
      simpa [spotPoint, hik] using h2
    · have hab := abs_le.mp (hle i hi2)
      have hi2' : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
      simp only [spotPoint, hik, hi2, ↓reduceIte]
      split_ifs with hi
      · exact ⟨div_nonneg (h01 i (by omega)) hρ.le, (div_le_one hρ).mpr hab.2⟩
      · exact ⟨by rw [le_div_iff₀ hρ]; linarith, (div_le_one hρ).mpr hab.2⟩

/-- **The spot direction of a near point.** If the offsets (other than slot 2) are at most `1/32`
in size, `r > 0` and `φ₁ ≥ 0`, some direction `dir` and radius `ρ ∈ (0, 1/32]` have
`sign · ρ = o_slot` and every offset at most `ρ` in size.

Proof steps:
* The direction: slot `j`, sign of `o_j` -/
theorem exists_spotDir {sigma : ℕ} {p : ChartPoint} (hp0 : 0 < p 0) (hp1 : 0 ≤ p 1)
    (hbox : ∀ j : Fin 6, j ≠ 2 → |spotOffset sigma p j| ≤ 1 / 32) :
    ∃ (dir : Fin 8) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 32 ∧
      ((spotDirs dir).2 : ℝ) * ρ = spotOffset sigma p (spotDirs dir).1 ∧
      ∀ j : Fin 6, j ≠ 2 → |spotOffset sigma p j| ≤ ρ := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.erase (2 : Fin 6)).exists_max_image
    (fun j => |spotOffset sigma p j|) ⟨0, by simp⟩
  have hj2 : j ≠ 2 := Finset.ne_of_mem_erase hj
  have hmax' : ∀ i : Fin 6, i ≠ 2 → |spotOffset sigma p i| ≤ |spotOffset sigma p j| :=
    fun i hi => hmax i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have ho0 : spotOffset sigma p 0 = p 0 := by simp [spotOffset]
  have ho1 : spotOffset sigma p 1 = p 1 := by simp [spotOffset]
  have hpos : 0 < |spotOffset sigma p j| :=
    lt_of_lt_of_le (by rw [ho0, abs_of_pos hp0]; exact hp0) (hmax' 0 (by decide))
  have hle := hbox j hj2
  have key : ∀ dir : Fin 8, (spotDirs dir).1 = j →
      ((spotDirs dir).2 : ℝ) * |spotOffset sigma p j| = spotOffset sigma p j →
      ∃ (dir : Fin 8) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 32 ∧
        ((spotDirs dir).2 : ℝ) * ρ = spotOffset sigma p (spotDirs dir).1 ∧
        ∀ j : Fin 6, j ≠ 2 → |spotOffset sigma p j| ≤ ρ :=
    fun dir hdj hsign => ⟨dir, _, hpos, hle, by rw [hdj]; exact hsign, hmax'⟩
  fin_cases j
  · exact key 0 rfl (by simp [spotDirs, ho0, abs_of_pos hp0])
  · exact key 1 rfl (by simp [spotDirs, ho1, abs_of_nonneg hp1])
  · exact absurd rfl hj2
  · rcases le_or_gt 0 (spotOffset sigma p 3) with h | h
    · exact key 2 rfl (by simp [spotDirs, abs_of_nonneg h])
    · exact key 3 rfl (by simp [spotDirs, abs_of_neg h])
  · rcases le_or_gt 0 (spotOffset sigma p 4) with h | h
    · exact key 4 rfl (by simp [spotDirs, abs_of_nonneg h])
    · exact key 5 rfl (by simp [spotDirs, abs_of_neg h])
  · rcases le_or_gt 0 (spotOffset sigma p 5) with h | h
    · exact key 6 rfl (by simp [spotDirs, abs_of_nonneg h])
    · exact key 7 rfl (by simp [spotDirs, abs_of_neg h])

namespace ChartData

variable (D : ChartData)

/-- **A near point in the spot box is a spot chart's point**, with the same `m` and `w`. -/
theorem exists_spot_of_near {r : Fin 4} {e f : Fin 6} {sigma : ℕ}
    (hsp : D.spotOf r e f = some sigma) {p : ChartPoint} (hp0 : 0 < p 0) (hp1 : 0 ≤ p 1)
    (hp2 : 0 ≤ p 2 ∧ p 2 ≤ 1) (hbox : ∀ j : Fin 6, j ≠ 2 → |spotOffset sigma p j| ≤ 1 / 32) :
    ∃ (dir : Fin 8) (z' : ChartPoint), D.InAtlas (.ray r e f (.spot dir sigma)) ∧
      D.InDomain (.ray r e f (.spot dir sigma)) z' ∧
      D.m (.ray r e f (.spot dir sigma)) z' = D.m (.ray r e f .near) p ∧
      (ChartKind.ray r e f (.spot dir sigma)).w z' = (ChartKind.ray r e f .near).w p := by
  obtain ⟨dir, ρ, hρ, hρ32, hk, hle⟩ := exists_spotDir hp0 hp1 hbox
  have hsubs := spotSubs_spotPoint hρ.ne' hk
  refine ⟨dir, spotPoint dir sigma p ρ, hsp, D.inDomain_spotPoint hρ hρ32 ?_ hle hp2, ?_, ?_⟩
  · intro j hj
    fin_cases j
    · simpa [spotOffset] using hp0.le
    · simpa [spotOffset] using hp1
    all_goals simp at hj
  · rw [m_spot, hsubs]
  · rw [ChartKind.w_spot, hsubs]

/-- The spot zone's conditions give the box of `exists_spot_of_near`. -/
theorem spotBox_of_le {sigma : ℕ} {p : ChartPoint} (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1)
    (h0 : p 0 - 1 / 32 ≤ 0) (h1 : p 1 - 1 / 32 ≤ 0) (h3 : p 3 - (sigma : ℝ) / 4 - 1 / 32 ≤ 0)
    (h3' : -(p 3 - (sigma : ℝ) / 4) - 1 / 32 ≤ 0) (h4 : p 4 - 1 / 32 ≤ 0)
    (h4' : -p 4 - 1 / 32 ≤ 0) (h5 : p 5 - 1 / 32 ≤ 0) (h5' : -p 5 - 1 / 32 ≤ 0) :
    ∀ j : Fin 6, j ≠ 2 → |spotOffset sigma p j| ≤ 1 / 32 := by
  intro j hj
  fin_cases j
  · change |p 0 - 0| ≤ 1 / 32
    rw [sub_zero, abs_of_nonneg hp0]; linarith
  · change |p 1 - 0| ≤ 1 / 32
    rw [sub_zero, abs_of_nonneg hp1]; linarith
  · exact absurd rfl hj
  · change |p 3 - (sigma : ℝ) / 4| ≤ 1 / 32
    rw [abs_le]; constructor <;> linarith
  · change |p 4 - 0| ≤ 1 / 32
    rw [sub_zero, abs_le]; constructor <;> linarith
  · change |p 5 - 0| ≤ 1 / 32
    rw [sub_zero, abs_le]; constructor <;> linarith

/-- **Spot zone hand-over from the near chart.** -/
theorem exists_handover_spot_near {r : Fin 4} {e f : Fin 6} {sigma : ℕ} {z : ChartPoint}
    (hz : D.InDomain (.ray r e f .near) z) (hw : (ChartKind.ray r e f .near).w z ≠ 0)
    (hzone : D.InZone (.spot sigma) (.ray r e f .near) z) :
    ∃ k' z', D.HandsOver (.ray r e f .near) z k' z' := by
  obtain ⟨happ, hpolys⟩ := hzone
  have hsp : D.spotOf r e f = some sigma := by simpa [zoneApplies] using happ
  simp only [zonePolys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpolys
  obtain ⟨p0, p1, p3, p3', p4, p4', p5, p5'⟩ := hpolys
  obtain ⟨⟨h0, -⟩, ⟨h1, -⟩, h2, ⟨h3, -⟩, -, -⟩ := D.inDomain_ray_near.mp hz
  have hs : z 0 * z 3 ≠ 0 := ChartKind.s_ne_zero_of_w_ne_zero hw
  have hz0 : 0 < z 0 := lt_of_le_of_ne h0 fun h => hs (by rw [← h, zero_mul])
  obtain ⟨dir, z', hat, hdom, hm', hw'⟩ := D.exists_spot_of_near hsp hz0 h1 h2
    (spotBox_of_le h0 h1 p0 p1 p3 p3' p4 p4' p5 p5')
  exact ⟨_, z', by simp [ChartKind.rank], hat, hdom, ⟨1, one_pos, by rw [one_smul, hm']⟩, hw'⟩

/-- **Spot zone hand-over from the corner-mid chart**, read in near coordinates
`(r, σ τ, φ₂, σ, v)`. -/
theorem exists_handover_spot_cornerMid {r : Fin 4} {e f : Fin 6} {sigma : ℕ} {z : ChartPoint}
    (hz : D.InDomain (.ray r e f .cornerMid) z) (hw : (ChartKind.ray r e f .cornerMid).w z ≠ 0)
    (hzone : D.InZone (.spot sigma) (.ray r e f .cornerMid) z) :
    ∃ k' z', D.HandsOver (.ray r e f .cornerMid) z k' z' := by
  obtain ⟨happ, hpolys⟩ := hzone
  have hsp : D.spotOf r e f = some sigma := by simpa [zoneApplies] using happ
  simp only [zonePolys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpolys
  obtain ⟨p0, p1, p3, p3', p4, p4', p5, p5'⟩ := hpolys
  obtain ⟨⟨h0, -⟩, ⟨h1, -⟩, h2, ⟨h3, -⟩, -, -⟩ := D.inDomain_ray_cornerMid.mp hz
  have hs : z 0 * z 3 ≠ 0 := ChartKind.s_ne_zero_of_w_ne_zero hw
  have hz0 : 0 < z 0 := lt_of_le_of_ne h0 fun h => hs (by rw [← h, zero_mul])
  set p : ChartPoint := ![z 0, z 3 * z 1, z 2, z 3, z 4, z 5] with hp
  have hp1 : 0 ≤ p 1 := mul_nonneg h3 h1
  obtain ⟨dir, z', hat, hdom, hm', hw'⟩ := D.exists_spot_of_near hsp (p := p) hz0 hp1 h2
    (spotBox_of_le (p := p) h0 hp1 p0 p1 p3 p3' p4 p4' p5 p5')
  refine ⟨_, z', by simp [ChartKind.rank], hat, hdom, ⟨1, one_pos, ?_⟩, ?_⟩
  · rw [one_smul, hm']
    rfl
  · rw [hw']
    rfl

end ChartData

end Nieuwland.HigherDimensions.Charts
