import HigherDimensions.Modules.Charts.Handover.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi

/-!
# The edge and ray zones

A mirror `m` in the chamber is `Σₖ λₖ rayₖ` with `λ = lam m ≥ 0` (`Valid.eq_sum_lam_smul`); its
first coordinate is positive on the polar and edge charts' domains (`m_zero_polar`,
`Valid.one_le_edgeM`), so not every `λₖ` is `0`.

- **Edge zone `e`** (`exists_edge_point`): with the rays `A, B, C, D = edgeRayIds e` and
  `L = λ_A + λ_B > 0`, `m = L ((1 - x) A + x B + ρ ((1 - φ) C + φ D))` for `x = λ_B / L`,
  `ρ = (λ_C + λ_D) / L`, `φ = λ_D / (λ_C + λ_D)`; the near patch at `(x, ρ, φ, s / ρ, v)` if
  `s ≤ 4 ρ`, else the far patch at `(x, s, φ, ρ / s, v)`.
- **Ray zone `r`** (`exists_ray_point`): with `B ≠ r` a ray of largest weight, the edge `e = {r, B}`
  (`exists_edge_of_ne`), `R = λ_B + λ_C + λ_D ≤ λ_r / 8` and `λ_r > 0`,
  `m = λ_r (r + ρ ((1 - φ₁) B + φ₁ ((1 - φ₂) C + φ₂ D)))` for `ρ = R / λ_r`,
  `φ₁ = (λ_C + λ_D) / R ≤ 2/3`, `φ₂ = λ_D / (λ_C + λ_D)`; near at `(ρ, φ₁, φ₂, s / ρ, v)` if
  `s ≤ 4 ρ`, else far at `(s, φ₁, φ₂, ρ / s, v)`.

In both, the target has the source's face, `s` and `v`, so the same `w = faceW f s v₁ v₂`.
-/

namespace Nieuwland.HigherDimensions.Charts

open Finset

/-! ## Finite facts about the chamber's edges -/

theorem edgeRayIds_bijective : ∀ e : Fin 6, Function.Bijective (edgeRayIds e) := by
  decide

/-- For rays `r ≠ B` the edge `{r, B}` orders the rays as `(r, B, C, D)`. -/
theorem exists_edge_of_ne : ∀ r B : Fin 4, r ≠ B → ∃ e : Fin 6, edgeHasRay e r = true ∧
    rayRayIds r e 0 = r ∧ rayRayIds r e 1 = B ∧ Function.Bijective (rayRayIds r e) := by
  decide

/-! ## The weights of a mirror -/

/-- A sum over the four rays, reordered by a bijection `π`. -/
theorem sum_four_perm {M : Type*} [AddCommMonoid M] {π : Fin 4 → Fin 4}
    (hπ : Function.Bijective π) (g : Fin 4 → M) :
    ∑ k, g k = g (π 0) + g (π 1) + g (π 2) + g (π 3) := by
  rw [← (Equiv.ofBijective π hπ).sum_comp, Fin.sum_univ_four]
  rfl

namespace ChartData

variable (D : ChartData)

/-- **A mirror is the combination of the rays with its weights.** -/
theorem Valid.eq_sum_lam_smul {D : ChartData} (hD : D.Valid) (m : Fin 4 → ℝ) :
    m = ∑ k, D.lam m k • D.rayVec k := by
  funext i
  rw [Finset.sum_apply, ← hD.sum_lam_mul m i]
  rfl

/-- The same, with the rays in the order of a bijection `π`. -/
theorem Valid.eq_lam_smul_perm {D : ChartData} (hD : D.Valid) (m : Fin 4 → ℝ) {π : Fin 4 → Fin 4}
    (hπ : Function.Bijective π) :
    m = D.lam m (π 0) • D.rayVec (π 0) + D.lam m (π 1) • D.rayVec (π 1) +
      D.lam m (π 2) • D.rayVec (π 2) + D.lam m (π 3) • D.rayVec (π 3) := by
  conv_lhs => rw [hD.eq_sum_lam_smul m]
  exact sum_four_perm hπ _

/-- A mirror with a positive first coordinate has a positive weight sum: not all `λₖ` vanish. -/
theorem Valid.exists_lam_ne_zero {D : ChartData} (hD : D.Valid) {m : Fin 4 → ℝ} (hm0 : 0 < m 0) :
    ∃ k, D.lam m k ≠ 0 := by
  by_contra h
  push Not at h
  have := hD.sum_lam_mul m 0
  simp only [h, zero_mul, Finset.sum_const_zero] at this
  linarith

/-- The first coordinate of a ray is at least `1`. -/
theorem Valid.one_le_rayVec {D : ChartData} (hD : D.Valid) (k : Fin 4) : 1 ≤ D.rayVec k 0 := by
  have := hD.rays_pos k
  simp only [rayVec]
  exact_mod_cast this

theorem m_zero_polar (f : Fin 6) (z : ChartPoint) : D.m (.polar f) z 0 = 1 := rfl

/-- The first coordinate of `edgeM` is at least `1` for nonnegative weights. -/
theorem Valid.one_le_edgeM {D : ChartData} (hD : D.Valid) (e : Fin 6) {x ρ φ : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ 1) (hρ : 0 ≤ ρ) (hφ : 0 ≤ φ) (hφ' : φ ≤ 1) : 1 ≤ D.edgeM e x ρ φ 0 := by
  simp only [edgeM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hA := hD.one_le_rayVec (edgeRayIds e 0)
  have hB := hD.one_le_rayVec (edgeRayIds e 1)
  have hC := hD.one_le_rayVec (edgeRayIds e 2)
  have hD' := hD.one_le_rayVec (edgeRayIds e 3)
  have h1 : 0 ≤ ρ * (1 - φ) := mul_nonneg hρ (by linarith)
  have h2 : 0 ≤ ρ * φ := mul_nonneg hρ hφ
  nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 1 - x),
    mul_le_mul_of_nonneg_left hB hx,
    mul_nonneg h1 (by linarith : (0 : ℝ) ≤ D.rayVec (edgeRayIds e 2) 0),
    mul_nonneg h2 (by linarith : (0 : ℝ) ≤ D.rayVec (edgeRayIds e 3) 0)]

/-! ## The edge zone -/

/-- **Edge zone, in the chamber's terms.** A mirror `m` in the chamber with `m₀ > 0` whose weights
satisfy the edge zone's conditions, and `s ∈ (0, 1]`, `v ∈ [-1, 1]²`, are reached by a patch of
the edge chart of `e` on face `f`: the same `m` up to a positive factor, and `w = faceW f s v`.

Proof steps:
* `L = λ_A + λ_B > 0`, else every weight vanishes
* The coordinates `x, ρ, φ` and their ranges
* `m = L • edgeM e x ρ φ` -/
theorem exists_edge_point {D : ChartData} (hD : D.Valid) {e : Fin 6} {m : Fin 4 → ℝ}
    (hm : m ∈ D.chamber) (hm0 : 0 < m 0)
    (hx₁ : (D.lam m (edgeRayIds e 0) + D.lam m (edgeRayIds e 1)) / 32 - D.lam m (edgeRayIds e 1)
      ≤ 0)
    (hx₂ : D.lam m (edgeRayIds e 1) -
      31 / 32 * (D.lam m (edgeRayIds e 0) + D.lam m (edgeRayIds e 1)) ≤ 0)
    (hρ : D.lam m (edgeRayIds e 2) + D.lam m (edgeRayIds e 3) -
      (D.lam m (edgeRayIds e 0) + D.lam m (edgeRayIds e 1)) / 16 ≤ 0)
    {s v₁ v₂ : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hv₁ : -1 ≤ v₁ ∧ v₁ ≤ 1) (hv₂ : -1 ≤ v₂ ∧ v₂ ≤ 1)
    (f : Fin 6) :
    ∃ (p : EdgePatch) (z' : ChartPoint), D.InDomain (.edge e f p) z' ∧
      (∃ t : ℝ, 0 < t ∧ m = t • D.m (.edge e f p) z') ∧
      (ChartKind.edge e f p).w z' = faceW f s v₁ v₂ := by
  have hm' := hD.eq_lam_smul_perm m (edgeRayIds_bijective e)
  set lA := D.lam m (edgeRayIds e 0)
  set lB := D.lam m (edgeRayIds e 1)
  set lC := D.lam m (edgeRayIds e 2)
  set lD := D.lam m (edgeRayIds e 3)
  have hA0 : 0 ≤ lA := hm _
  have hB0 : 0 ≤ lB := hm _
  have hC0 : 0 ≤ lC := hm _
  have hD0 : 0 ≤ lD := hm _
  have hL : 0 < lA + lB := by
    rcases (add_nonneg hA0 hB0).lt_or_eq with h | h
    · exact h
    · exfalso
      have hA : lA = 0 := by linarith
      have hB : lB = 0 := by linarith
      have hC : lC = 0 := by linarith
      have hD' : lD = 0 := by linarith
      have h0 := congrFun hm' 0
      simp only [hA, hB, hC, hD', zero_smul, add_zero, Pi.zero_apply] at h0
      linarith
  have hL' := hL.ne'
  have hCD0 := add_nonneg hC0 hD0
  have hx0 : 1 / 32 ≤ lB / (lA + lB) := by rw [le_div_iff₀ hL]; linarith
  have hx1 : lB / (lA + lB) ≤ 31 / 32 := by rw [div_le_iff₀ hL]; linarith
  have hρ0 : 0 ≤ (lC + lD) / (lA + lB) := div_nonneg hCD0 hL.le
  have hρ16 : (lC + lD) / (lA + lB) ≤ 1 / 16 := by rw [div_le_iff₀ hL]; linarith
  have hφ0 : 0 ≤ lD / (lC + lD) := div_nonneg hD0 hCD0
  have hφ1 : lD / (lC + lD) ≤ 1 := div_le_one_of_le₀ (by linarith) hCD0
  have hcoef : m = (lA + lB) • D.edgeM e (lB / (lA + lB)) ((lC + lD) / (lA + lB))
      (lD / (lC + lD)) := by
    have hA' : (lA + lB) * (1 - lB / (lA + lB)) = lA := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hL']; ring
    have hB' : (lA + lB) * (lB / (lA + lB)) = lB := mul_div_cancel₀ _ hL'
    have hC' : (lA + lB) * ((lC + lD) / (lA + lB) * (1 - lD / (lC + lD))) = lC := by
      rcases hCD0.lt_or_eq with h | h
      · rw [← mul_assoc, mul_div_cancel₀ _ hL', mul_sub, mul_one, mul_div_cancel₀ _ h.ne']
        ring
      · have hC : lC = 0 := by linarith
        have hD' : lD = 0 := by linarith
        rw [hC, hD']; simp
    have hD'' : (lA + lB) * ((lC + lD) / (lA + lB) * (lD / (lC + lD))) = lD := by
      rcases hCD0.lt_or_eq with h | h
      · rw [← mul_assoc, mul_div_cancel₀ _ hL', mul_div_cancel₀ _ h.ne']
      · have hD' : lD = 0 := by linarith
        rw [hD']; simp
    rw [hm']
    simp only [edgeM, smul_add, smul_smul, hA', hB', hC', hD'']
  set x := lB / (lA + lB)
  set ρ := (lC + lD) / (lA + lB)
  set φ := lD / (lC + lD)
  by_cases hnear : s ≤ 4 * ρ
  · have hρpos : 0 < ρ := by linarith
    refine ⟨.near, ![x, ρ, φ, s / ρ, v₁, v₂], ?_, ⟨lA + lB, hL, hcoef⟩, ?_⟩
    · rw [D.inDomain_edge_near]
      refine ⟨⟨hx0, hx1⟩, ⟨hρ0, hρ16⟩, ⟨hφ0, hφ1⟩, ⟨?_, ?_⟩, hv₁, hv₂⟩
      · change 0 ≤ s / ρ
        positivity
      · change s / ρ ≤ 4
        rw [div_le_iff₀ hρpos]
        linarith
    · change faceW f (ρ * (s / ρ)) v₁ v₂ = faceW f s v₁ v₂
      rw [mul_div_cancel₀ _ hρpos.ne']
  · push Not at hnear
    refine ⟨.far, ![x, s, φ, ρ / s, v₁, v₂], ?_, ⟨lA + lB, hL, ?_⟩, rfl⟩
    · rw [D.inDomain_edge_far]
      refine ⟨⟨hx0, hx1⟩, ⟨hs.le, hs₁⟩, ⟨hφ0, hφ1⟩, ⟨?_, ?_⟩, hv₁, hv₂⟩
      · change 0 ≤ ρ / s
        positivity
      · change ρ / s ≤ 1 / 4
        rw [div_le_iff₀ hs]
        linarith
    · change m = (lA + lB) • D.edgeM e x (s * (ρ / s)) φ
      rw [mul_div_cancel₀ _ hs.ne']
      exact hcoef

/-! ## The ray zone -/

/-- **Ray zone, in the chamber's terms.** A mirror `m` in the chamber with `m₀ > 0` whose other
weights sum to at most `λ_r / 8`, and `s ∈ (0, 1]`, `v ∈ [-1, 1]²`, are reached by a near or far
patch of a ray chart of `r` (on an edge through `r`) on face `f`.

Proof steps:
* `B`: a ray `≠ r` of largest weight, and the edge `e = {r, B}`
* `C, D ≠ r`, so their weights are at most `λ_B`
* `λ_r > 0`, else every weight vanishes
* The coordinates `ρ, φ₁, φ₂` and their ranges
* `m = λ_r • rayM r e ρ φ₁ φ₂` -/
theorem exists_ray_point {D : ChartData} (hD : D.Valid) {r : Fin 4} {m : Fin 4 → ℝ}
    (hm : m ∈ D.chamber) (hm0 : 0 < m 0)
    (hray : (∑ j, D.lam m j) - D.lam m r - D.lam m r / 8 ≤ 0)
    {s v₁ v₂ : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hv₁ : -1 ≤ v₁ ∧ v₁ ≤ 1) (hv₂ : -1 ≤ v₂ ∧ v₂ ≤ 1)
    (f : Fin 6) :
    ∃ (e : Fin 6) (p : Patch) (z' : ChartPoint), (p = .near ∨ p = .far) ∧ edgeHasRay e r = true ∧
      D.InDomain (.ray r e f p) z' ∧ (∃ t : ℝ, 0 < t ∧ m = t • D.m (.ray r e f p) z') ∧
      (ChartKind.ray r e f p).w z' = faceW f s v₁ v₂ := by
  obtain ⟨B, hB, hBmax⟩ := (univ.erase r).exists_max_image (D.lam m)
    ⟨r + 1, mem_erase.mpr ⟨by fin_cases r <;> decide, mem_univ _⟩⟩
  have hBr : B ≠ r := ne_of_mem_erase hB
  obtain ⟨e, her, h0, h1, hπ⟩ := exists_edge_of_ne r B hBr.symm
  have hsum := sum_four_perm hπ (D.lam m)
  have hm' := hD.eq_lam_smul_perm m hπ
  have hCr : rayRayIds r e 2 ≠ r := fun h => absurd (hπ.injective (h.trans h0.symm)) (by decide)
  have hDr : rayRayIds r e 3 ≠ r := fun h => absurd (hπ.injective (h.trans h0.symm)) (by decide)
  have hCB := hBmax _ (mem_erase.mpr ⟨hCr, mem_univ _⟩)
  have hDB := hBmax _ (mem_erase.mpr ⟨hDr, mem_univ _⟩)
  rw [h0, h1] at hsum hm'
  rw [hsum] at hray
  set lA := D.lam m r
  set lB := D.lam m B
  set lC := D.lam m (rayRayIds r e 2)
  set lD := D.lam m (rayRayIds r e 3)
  have hA0 : 0 ≤ lA := hm _
  have hB0 : 0 ≤ lB := hm _
  have hC0 : 0 ≤ lC := hm _
  have hD0 : 0 ≤ lD := hm _
  have hR0 : 0 ≤ lB + lC + lD := by positivity
  have hCD0 := add_nonneg hC0 hD0
  have hA : 0 < lA := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hB : lB = 0 := by linarith
      have hC : lC = 0 := by linarith
      have hD' : lD = 0 := by linarith
      have h0 := congrFun hm' 0
      simp only [← h, hB, hC, hD', zero_smul, add_zero, Pi.zero_apply] at h0
      linarith
  have hρ0 : 0 ≤ (lB + lC + lD) / lA := div_nonneg hR0 hA.le
  have hρ8 : (lB + lC + lD) / lA ≤ 1 / 8 := by rw [div_le_iff₀ hA]; linarith
  have hφ₁0 : 0 ≤ (lC + lD) / (lB + lC + lD) := div_nonneg hCD0 hR0
  have hφ₁1 : (lC + lD) / (lB + lC + lD) ≤ 3 / 4 := by
    rcases hR0.lt_or_eq with h | h
    · rw [div_le_iff₀ h]; linarith
    · rw [← h, div_zero]; norm_num
  have hφ₂0 : 0 ≤ lD / (lC + lD) := div_nonneg hD0 hCD0
  have hφ₂1 : lD / (lC + lD) ≤ 1 := div_le_one_of_le₀ (by linarith) hCD0
  have hcoef : m = lA • D.rayM r e ((lB + lC + lD) / lA) ((lC + lD) / (lB + lC + lD))
      (lD / (lC + lD)) := by
    have hρφ : lA * ((lB + lC + lD) / lA * ((lC + lD) / (lB + lC + lD))) = lC + lD := by
      rw [← mul_assoc, mul_div_cancel₀ _ hA.ne']
      rcases hR0.lt_or_eq with h | h
      · exact mul_div_cancel₀ _ h.ne'
      · have hC : lC = 0 := by linarith
        have hD' : lD = 0 := by linarith
        rw [hC, hD']; simp
    have hB' : lA * ((lB + lC + lD) / lA * (1 - (lC + lD) / (lB + lC + lD))) = lB := by
      have : lA * ((lB + lC + lD) / lA * (1 - (lC + lD) / (lB + lC + lD))) =
          lA * ((lB + lC + lD) / lA) - lA * ((lB + lC + lD) / lA * ((lC + lD) / (lB + lC + lD))) :=
        by ring
      rw [this, hρφ, mul_div_cancel₀ _ hA.ne']
      ring
    have hC' : lA * ((lB + lC + lD) / lA * ((lC + lD) / (lB + lC + lD)) * (1 - lD / (lC + lD))) =
        lC := by
      rw [← mul_assoc, hρφ]
      rcases hCD0.lt_or_eq with h | h
      · rw [mul_sub, mul_one, mul_div_cancel₀ _ h.ne']; ring
      · have hC : lC = 0 := by linarith
        have hD' : lD = 0 := by linarith
        rw [hC, hD']; simp
    have hD'' : lA * ((lB + lC + lD) / lA * ((lC + lD) / (lB + lC + lD)) * (lD / (lC + lD))) =
        lD := by
      rw [← mul_assoc, hρφ]
      rcases hCD0.lt_or_eq with h | h
      · exact mul_div_cancel₀ _ h.ne'
      · have hD' : lD = 0 := by linarith
        rw [hD']; simp
    rw [hm']
    simp only [rayM, smul_add, smul_smul, h0, h1, hB', hC', hD'']
  set ρ := (lB + lC + lD) / lA
  set φ₁ := (lC + lD) / (lB + lC + lD)
  set φ₂ := lD / (lC + lD)
  by_cases hnear : s ≤ 4 * ρ
  · have hρpos : 0 < ρ := by linarith
    refine ⟨e, .near, ![ρ, φ₁, φ₂, s / ρ, v₁, v₂], Or.inl rfl, her, ?_, ⟨lA, hA, hcoef⟩, ?_⟩
    · rw [D.inDomain_ray_near]
      refine ⟨⟨hρ0, hρ8⟩, ⟨hφ₁0, hφ₁1⟩, ⟨hφ₂0, hφ₂1⟩, ⟨?_, ?_⟩, hv₁, hv₂⟩
      · change 0 ≤ s / ρ
        positivity
      · change s / ρ ≤ 4
        rw [div_le_iff₀ hρpos]
        linarith
    · change faceW f (ρ * (s / ρ)) v₁ v₂ = faceW f s v₁ v₂
      rw [mul_div_cancel₀ _ hρpos.ne']
  · push Not at hnear
    refine ⟨e, .far, ![s, φ₁, φ₂, ρ / s, v₁, v₂], Or.inr rfl, her, ?_, ⟨lA, hA, ?_⟩, rfl⟩
    · rw [D.inDomain_ray_far]
      refine ⟨⟨hs.le, hs₁⟩, ⟨hφ₁0, hφ₁1⟩, ⟨hφ₂0, hφ₂1⟩, ⟨?_, ?_⟩, hv₁, hv₂⟩
      · change 0 ≤ ρ / s
        positivity
      · change ρ / s ≤ 1 / 4
        rw [div_le_iff₀ hs]
        linarith
    · change m = lA • D.rayM r e (s * (ρ / s)) φ₁ φ₂
      rw [mul_div_cancel₀ _ hs.ne']
      exact hcoef

/-! ## The hand-overs -/

/-- **Edge zone hand-over** (from the polar chart). -/
theorem exists_handover_edge {D : ChartData} (hD : D.Valid) {e f : Fin 6} {z : ChartPoint}
    (hz : D.InDomain (.polar f) z) (hm : D.m (.polar f) z ∈ D.chamber)
    (hw : (ChartKind.polar f).w z ≠ 0) (hzone : D.InZone (.edge e) (.polar f) z) :
    ∃ k' z', D.HandsOver (.polar f) z k' z' := by
  obtain ⟨-, -, -, ⟨h3, h3'⟩, hv₁, hv₂⟩ := D.inDomain_polar.mp hz
  have hpolys := hzone.2
  simp only [zonePolys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpolys
  obtain ⟨hx₁, hx₂, hρ, -⟩ := hpolys
  have hs : z 3 ≠ 0 := ChartKind.s_ne_zero_of_w_ne_zero hw
  obtain ⟨p, z', hz', hmt, hw'⟩ := exists_edge_point hD hm (by rw [m_zero_polar]; norm_num)
    hx₁ hx₂ hρ (lt_of_le_of_ne h3 (Ne.symm hs)) h3' hv₁ hv₂ f
  exact ⟨.edge e f p, z', by simp [ChartKind.rank], trivial, hz', hmt, hw'⟩

/-- **Ray zone hand-over** (from a chart of rank above 2: the polar and edge charts), given the
source's `m₀ > 0`, `s ≥ 0` and `v ∈ [-1, 1]²`. -/
theorem exists_handover_ray {D : ChartData} (hD : D.Valid) {r : Fin 4} {k : ChartKind}
    {z : ChartPoint} (hrank : 2 < k.rank) (hm : D.m k z ∈ D.chamber) (hm0 : 0 < D.m k z 0)
    (hs0 : 0 ≤ k.s z) (hv₁ : -1 ≤ k.v z 0 ∧ k.v z 0 ≤ 1) (hv₂ : -1 ≤ k.v z 1 ∧ k.v z 1 ≤ 1)
    (hw : k.w z ≠ 0) (hzone : D.InZone (.ray r) k z) : ∃ k' z', D.HandsOver k z k' z' := by
  have hpolys := hzone.2
  simp only [zonePolys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpolys
  obtain ⟨hray, hs1⟩ := hpolys
  have hs : 0 < k.s z := lt_of_le_of_ne hs0 (Ne.symm (ChartKind.s_ne_zero_of_w_ne_zero hw))
  obtain ⟨e, p, z', hp, her, hz', hmt, hw'⟩ :=
    exists_ray_point hD hm hm0 hray hs (by linarith) hv₁ hv₂ k.face
  refine ⟨.ray r e k.face p, z', ?_, ?_, hz', hmt, hw'⟩
  · rcases hp with rfl | rfl <;> exact hrank
  · rcases hp with rfl | rfl <;> exact her

/-- The ray zone from the polar chart. -/
theorem exists_handover_ray_polar {D : ChartData} (hD : D.Valid) {r : Fin 4} {f : Fin 6}
    {z : ChartPoint} (hz : D.InDomain (.polar f) z) (hm : D.m (.polar f) z ∈ D.chamber)
    (hw : (ChartKind.polar f).w z ≠ 0) (hzone : D.InZone (.ray r) (.polar f) z) :
    ∃ k' z', D.HandsOver (.polar f) z k' z' := by
  obtain ⟨-, -, -, ⟨h3, -⟩, hv₁, hv₂⟩ := D.inDomain_polar.mp hz
  exact exists_handover_ray hD (by simp [ChartKind.rank]) hm (by rw [m_zero_polar]; norm_num)
    h3 (by simpa [ChartKind.v] using hv₁) (by simpa [ChartKind.v] using hv₂) hw hzone

/-- The ray zone from an edge chart. -/
theorem exists_handover_ray_edge {D : ChartData} (hD : D.Valid) {r : Fin 4} {e f : Fin 6}
    {p : EdgePatch} {z : ChartPoint} (hz : D.InDomain (.edge e f p) z)
    (hm : D.m (.edge e f p) z ∈ D.chamber) (hw : (ChartKind.edge e f p).w z ≠ 0)
    (hzone : D.InZone (.ray r) (.edge e f p) z) :
    ∃ k' z', D.HandsOver (.edge e f p) z k' z' := by
  cases p with
  | near =>
    obtain ⟨⟨h0, h0'⟩, ⟨h1, -⟩, ⟨h2, h2'⟩, ⟨h3, -⟩, hv₁, hv₂⟩ := D.inDomain_edge_near.mp hz
    refine exists_handover_ray hD (by simp [ChartKind.rank]) hm ?_ (mul_nonneg h1 h3)
      (by simpa [ChartKind.v] using hv₁) (by simpa [ChartKind.v] using hv₂) hw hzone
    exact lt_of_lt_of_le one_pos (hD.one_le_edgeM e (by linarith) (by linarith) h1 h2 h2')
  | far =>
    obtain ⟨⟨h0, h0'⟩, ⟨h1, -⟩, ⟨h2, h2'⟩, ⟨h3, -⟩, hv₁, hv₂⟩ := D.inDomain_edge_far.mp hz
    refine exists_handover_ray hD (by simp [ChartKind.rank]) hm ?_ h1
      (by simpa [ChartKind.v] using hv₁) (by simpa [ChartKind.v] using hv₂) hw hzone
    exact lt_of_lt_of_le one_pos
      (hD.one_le_edgeM e (by linarith) (by linarith) (mul_nonneg h1 h3) h2 h2')

end ChartData

end Nieuwland.HigherDimensions.Charts
