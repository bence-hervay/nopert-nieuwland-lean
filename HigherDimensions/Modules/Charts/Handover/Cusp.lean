import HigherDimensions.Modules.Charts.Handover.Basic

/-!
# The cusp zones

Near a cusp (`r = τ = 0`, the rotation axis at the cube corner `c`) a point `p` of a ray's
corner-mid chart `(r, τ, φ₂, σ, v₁, v₂)` has the offsets `o = (r, τ, ·, ·, 1 - c₁ v₁, 1 - c₂ v₂)`
(`cuspOffset`, `cⱼ = cornerSign c j`), all `≥ 0` on the domain. In the cusp zone they are at most
`1/16`. Let `ρ = o_j` be the largest, at slot `j = cuspDirs dir`. The cusp chart
`(r, e, f, cusp dir c)` at `cuspPoint` (`ρ` in slot `j`, `φ₂, σ` in slots 2 and 3, `o_i / ρ`
elsewhere) lies in its domain (`inDomain_cuspPoint`) and its blow-up gives back `p`
(`cuspSubs_cuspPoint`).
-/

namespace Nieuwland.HigherDimensions.Charts

/-- The offsets of a corner-mid point `p` from the cusp `r = τ = 0`, `v = c` (slots 2 and 3 are
not offsets and keep `p`). -/
noncomputable def cuspOffset (c : Fin 4) (p : ChartPoint) : Fin 6 → ℝ
  | 4 => 1 - cornerSign c 0 * p 4
  | 5 => 1 - cornerSign c 1 * p 5
  | i => p i

/-- The cusp chart's point for the corner-mid point `p`, the direction `dir` and the radius
`ρ`. -/
noncomputable def cuspPoint (dir c : Fin 4) (p : ChartPoint) (ρ : ℝ) : ChartPoint := fun i =>
  if i = cuspDirs dir then ρ else if i = 2 ∨ i = 3 then p i else cuspOffset c p i / ρ

theorem cornerSign_mul_self (c : Fin 4) (j : Fin 2) : cornerSign c j * cornerSign c j = 1 := by
  unfold cornerSign
  split_ifs <;> norm_num

theorem cuspDirs_ne_two (dir : Fin 4) : cuspDirs dir ≠ 2 := by
  fin_cases dir <;> decide

theorem cuspDirs_ne_three (dir : Fin 4) : cuspDirs dir ≠ 3 := by
  fin_cases dir <;> decide

/-- The offsets of `cuspSubs` read from a cusp chart point: `ρ = z k` in slot `k = cuspDirs dir`,
`ρ z j` in the others. -/
def cuspOff (dir : Fin 4) (z : ChartPoint) (j : Fin 6) : ℝ :=
  if j = cuspDirs dir then z j else z (cuspDirs dir) * z j

theorem cuspSubs_eq (dir c : Fin 4) (z : ChartPoint) :
    cuspSubs dir c z = ![cuspOff dir z 0, cuspOff dir z 1, z 2, z 3,
      cornerSign c 0 * (1 - cuspOff dir z 4), cornerSign c 1 * (1 - cuspOff dir z 5)] := by
  funext i
  fin_cases i <;> rfl

/-- **The cusp blow-up gives back the corner-mid point.**

Proof steps:
* Every offset is read back -/
theorem cuspSubs_cuspPoint {dir c : Fin 4} {p : ChartPoint} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hk : ρ = cuspOffset c p (cuspDirs dir)) : cuspSubs dir c (cuspPoint dir c p ρ) = p := by
  have hoff : ∀ j : Fin 6, j ≠ 2 → j ≠ 3 →
      cuspOff dir (cuspPoint dir c p ρ) j = cuspOffset c p j := by
    intro j hj2 hj3
    by_cases hj : j = cuspDirs dir
    · subst hj
      simp [cuspOff, cuspPoint, hk]
    · simp only [cuspOff, hj, cuspPoint, hj2, hj3, or_self, ↓reduceIte]
      rw [mul_div_cancel₀ _ hρ]
  rw [cuspSubs_eq]
  funext i
  fin_cases i
  · exact hoff 0 (by decide) (by decide)
  · exact hoff 1 (by decide) (by decide)
  · change cuspPoint dir c p ρ 2 = p 2
    simp [cuspPoint, (cuspDirs_ne_two dir).symm]
  · change cuspPoint dir c p ρ 3 = p 3
    simp [cuspPoint, (cuspDirs_ne_three dir).symm]
  · change cornerSign c 0 * (1 - cuspOff dir (cuspPoint dir c p ρ) 4) = p 4
    rw [hoff 4 (by decide) (by decide)]
    change cornerSign c 0 * (1 - (1 - cornerSign c 0 * p 4)) = p 4
    linear_combination p 4 * cornerSign_mul_self c 0
  · change cornerSign c 1 * (1 - cuspOff dir (cuspPoint dir c p ρ) 5) = p 5
    rw [hoff 5 (by decide) (by decide)]
    change cornerSign c 1 * (1 - (1 - cornerSign c 1 * p 5)) = p 5
    linear_combination p 5 * cornerSign_mul_self c 1

/-- The cusp chart's point lies in its domain: `ρ ≤ 1/16`, the offsets in `[0, ρ]`, `φ₂` and `σ`
in `[0, 1]`. -/
theorem ChartData.inDomain_cuspPoint (D : ChartData) {r : Fin 4} {e f : Fin 6} {dir c : Fin 4}
    {p : ChartPoint} {ρ : ℝ} (hρ : 0 < ρ) (hρ16 : ρ ≤ 1 / 16)
    (hoff : ∀ j : Fin 6, j ≠ 2 → j ≠ 3 → 0 ≤ cuspOffset c p j ∧ cuspOffset c p j ≤ ρ)
    (h2 : 0 ≤ p 2 ∧ p 2 ≤ 1) (h3 : 0 ≤ p 3 ∧ p 3 ≤ 1) :
    D.InDomain (.ray r e f (.cusp dir c)) (cuspPoint dir c p ρ) := by
  rw [D.inDomain_ray_cusp]
  intro i
  by_cases hik : i = cuspDirs dir
  · subst hik
    simpa [cuspPoint] using And.intro hρ.le hρ16
  · simp only [cuspPoint, hik, ↓reduceIte]
    split_ifs with h23
    · rcases h23 with rfl | rfl
      exacts [h2, h3]
    · push Not at h23
      obtain ⟨h0, h1⟩ := hoff i h23.1 h23.2
      exact ⟨div_nonneg h0 hρ.le, (div_le_one hρ).mpr h1⟩

/-- **The cusp direction of a corner-mid point.** If the offsets are in `[0, 1/16]` and `r > 0`,
some direction `dir` and radius `ρ ∈ (0, 1/16]` have `ρ = o_{cuspDirs dir}` and every offset at
most `ρ`. -/
theorem exists_cuspDir {c : Fin 4} {p : ChartPoint} (hp0 : 0 < p 0)
    (hbox : ∀ j : Fin 6, j ≠ 2 → j ≠ 3 → 0 ≤ cuspOffset c p j ∧ cuspOffset c p j ≤ 1 / 16) :
    ∃ (dir : Fin 4) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 16 ∧ ρ = cuspOffset c p (cuspDirs dir) ∧
      ∀ j : Fin 6, j ≠ 2 → j ≠ 3 → 0 ≤ cuspOffset c p j ∧ cuspOffset c p j ≤ ρ := by
  obtain ⟨j, hj, hmax⟩ := ({0, 1, 4, 5} : Finset (Fin 6)).exists_max_image (cuspOffset c p)
    ⟨0, by simp⟩
  have hmax' : ∀ i : Fin 6, i ≠ 2 → i ≠ 3 → cuspOffset c p i ≤ cuspOffset c p j := by
    intro i hi2 hi3
    refine hmax i ?_
    fin_cases i <;> simp_all
  have hpos : 0 < cuspOffset c p j :=
    lt_of_lt_of_le (show 0 < cuspOffset c p 0 from hp0) (hmax' 0 (by decide) (by decide))
  have key : ∀ dir : Fin 4, cuspDirs dir = j →
      ∃ (dir : Fin 4) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 16 ∧ ρ = cuspOffset c p (cuspDirs dir) ∧
        ∀ j : Fin 6, j ≠ 2 → j ≠ 3 → 0 ≤ cuspOffset c p j ∧ cuspOffset c p j ≤ ρ := by
    intro dir hdj
    have hj23 : j ≠ 2 ∧ j ≠ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    exact ⟨dir, _, hpos, (hbox j hj23.1 hj23.2).2, by rw [hdj],
      fun i hi2 hi3 => ⟨(hbox i hi2 hi3).1, hmax' i hi2 hi3⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  exacts [key 0 rfl, key 1 rfl, key 2 rfl, key 3 rfl]

theorem cornerSign_eq (c : Fin 4) (j : Fin 2) : cornerSign c j = 1 ∨ cornerSign c j = -1 := by
  unfold cornerSign
  split_ifs <;> simp

namespace ChartData

variable (D : ChartData)

/-- **Cusp zone hand-over** (from the corner-mid chart). -/
theorem exists_handover_cusp {r : Fin 4} {e f : Fin 6} {c : Fin 4} {z : ChartPoint}
    (hz : D.InDomain (.ray r e f .cornerMid) z) (hw : (ChartKind.ray r e f .cornerMid).w z ≠ 0)
    (hzone : D.InZone (.cusp c) (.ray r e f .cornerMid) z) :
    ∃ k' z', D.HandsOver (.ray r e f .cornerMid) z k' z' := by
  obtain ⟨happ, hpolys⟩ := hzone
  have hcu : D.cuspOf r e f = some c := by simpa [zoneApplies] using happ
  simp only [zonePolys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpolys
  obtain ⟨p0, p1, p4, p5⟩ := hpolys
  obtain ⟨⟨h0, -⟩, ⟨h1, -⟩, h2, h3, ⟨h4, h4'⟩, ⟨h5, h5'⟩⟩ := D.inDomain_ray_cornerMid.mp hz
  have hs : z 0 * z 3 ≠ 0 := ChartKind.s_ne_zero_of_w_ne_zero hw
  have hz0 : 0 < z 0 := lt_of_le_of_ne h0 fun h => hs (by rw [← h, zero_mul])
  have hbox : ∀ j : Fin 6, j ≠ 2 → j ≠ 3 → 0 ≤ cuspOffset c z j ∧ cuspOffset c z j ≤ 1 / 16 := by
    intro j hj2 hj3
    fin_cases j
    · exact ⟨h0, show z 0 ≤ 1 / 16 by linarith⟩
    · exact ⟨h1, show z 1 ≤ 1 / 16 by linarith⟩
    · exact absurd rfl hj2
    · exact absurd rfl hj3
    · change 0 ≤ 1 - cornerSign c 0 * z 4 ∧ 1 - cornerSign c 0 * z 4 ≤ 1 / 16
      rcases cornerSign_eq c 0 with h | h <;> rw [h] at p4 ⊢ <;> constructor <;> linarith
    · change 0 ≤ 1 - cornerSign c 1 * z 5 ∧ 1 - cornerSign c 1 * z 5 ≤ 1 / 16
      rcases cornerSign_eq c 1 with h | h <;> rw [h] at p5 ⊢ <;> constructor <;> linarith
  obtain ⟨dir, ρ, hρ, hρ16, hk, hle⟩ := exists_cuspDir hz0 hbox
  have hsubs := cuspSubs_cuspPoint hρ.ne' hk
  refine ⟨.ray r e f (.cusp dir c), cuspPoint dir c z ρ, by simp [ChartKind.rank], hcu,
    D.inDomain_cuspPoint hρ hρ16 hle h2 h3, ⟨1, one_pos, ?_⟩, ?_⟩
  · rw [one_smul, m_cusp, hsubs]
  · rw [ChartKind.w_cusp, hsubs]

end ChartData

end Nieuwland.HigherDimensions.Charts
