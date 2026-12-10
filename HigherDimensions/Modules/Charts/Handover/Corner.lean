import HigherDimensions.Modules.Charts.Handover.Basic

/-!
# The corner zone

A point `(r, φ₁, φ₂, σ, v)` of a ray's near chart (`s = r σ > 0`) with `φ₁ ≤ 1/4` and `σ ≤ 1` is
taken over by the corner-near chart at `(r, φ₁, φ₂, σ / φ₁, v)` if `σ ≤ 4 φ₁` (then `σ / φ₁ ≤ 4`),
and otherwise by the corner-mid chart at `(r, φ₁ / σ, φ₂, σ, v)` (`φ₁ / σ < 1/4`); the mirror is the
same (`φ₁ = σ (φ₁ / σ)`), and so is `s = r φ₁ (σ / φ₁) = r σ`.
-/

namespace Nieuwland.HigherDimensions.Charts

namespace ChartData

variable (D : ChartData)

/-- **Corner zone hand-over.**

Proof steps:
* Corner near: `σ' = σ / φ₁`
* Corner mid: `τ' = φ₁ / σ` -/
theorem exists_handover_corner {r : Fin 4} {e f : Fin 6} {z : ChartPoint}
    (hk : D.InAtlas (.ray r e f .near)) (hz : D.InDomain (.ray r e f .near) z)
    (hw : (ChartKind.ray r e f .near).w z ≠ 0) (hzone : D.InZone .corner (.ray r e f .near) z) :
    ∃ k' z', D.HandsOver (.ray r e f .near) z k' z' := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩, ⟨h5, h5'⟩⟩ :=
    D.inDomain_ray_near.mp hz
  have hpolys := hzone.2
  simp only [zonePolys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpolys
  obtain ⟨hφ, hσ⟩ := hpolys
  have hs : z 0 * z 3 ≠ 0 := ChartKind.s_ne_zero_of_w_ne_zero hw
  have hz0 : 0 < z 0 := lt_of_le_of_ne h0 fun h => hs (by rw [← h, zero_mul])
  have hz3 : 0 < z 3 := lt_of_le_of_ne h3 fun h => hs (by rw [← h, mul_zero])
  by_cases hc : z 3 ≤ 4 * z 1
  · have hz1 : 0 < z 1 := by linarith
    refine ⟨.ray r e f .cornerNear, ![z 0, z 1, z 2, z 3 / z 1, z 4, z 5],
      by simp [ChartKind.rank], hk, ?_, ⟨1, one_pos, by rw [one_smul]; rfl⟩, ?_⟩
    · rw [inDomain_ray_cornerNear]
      refine ⟨⟨h0, h0'⟩, ⟨h1, (by linarith : z 1 ≤ 1 / 4)⟩, ⟨h2, h2'⟩, ⟨?_, ?_⟩, ⟨h4, h4'⟩,
        ⟨h5, h5'⟩⟩
      · change 0 ≤ z 3 / z 1
        positivity
      · change z 3 / z 1 ≤ 4
        rw [div_le_iff₀ hz1]
        linarith
    · change faceW f (z 0 * z 1 * (z 3 / z 1)) (z 4) (z 5) = faceW f (z 0 * z 3) (z 4) (z 5)
      rw [mul_assoc, mul_div_cancel₀ _ hz1.ne']
  · push Not at hc
    refine ⟨.ray r e f .cornerMid, ![z 0, z 1 / z 3, z 2, z 3, z 4, z 5],
      by simp [ChartKind.rank], hk, ?_, ⟨1, one_pos, ?_⟩, rfl⟩
    · rw [inDomain_ray_cornerMid]
      refine ⟨⟨h0, h0'⟩, ⟨?_, ?_⟩, ⟨h2, h2'⟩, ⟨h3, (by linarith : z 3 ≤ 1)⟩, ⟨h4, h4'⟩,
        ⟨h5, h5'⟩⟩
      · change 0 ≤ z 1 / z 3
        positivity
      · change z 1 / z 3 ≤ 1 / 4
        rw [div_le_iff₀ hz3]
        linarith
    · change D.rayM r e (z 0) (z 1) (z 2) = 1 • D.rayM r e (z 0) (z 3 * (z 1 / z 3)) (z 2)
      rw [one_smul, mul_div_cancel₀ _ hz3.ne']

end ChartData

end Nieuwland.HigherDimensions.Charts
