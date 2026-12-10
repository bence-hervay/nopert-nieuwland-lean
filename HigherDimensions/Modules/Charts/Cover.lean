import HigherDimensions.Modules.Charts.Atlas
import HigherDimensions.Modules.Charts.Claim
import HigherDimensions.Modules.Charts.Handover.All
import HigherDimensions.Modules.Pose.Improper

/-!
# The cover: checked roots give a chain at every normal form

For a body with chart data `D` (`ChartData.Valid`) whose atlas's roots are all checked (`RootOK`),
every improper map `phi m w` in normal form (`m` in the chamber with `m₀ = 1`, `0 < |w|∞ ≤ 1`, no
proper symmetry increases the trace) has an antipodal chain:

- the polar point of `(m, w)` (`(a, b, c) = (m₁, m₂, m₃)`, the cube face of `w`, `s = |w|∞ > 0`)
  lies in the polar chart's domain, and the atlas's root boxes tile every chart's domain;
- at a point with `w ≠ 0` every radius variable is positive, so a trace leaf there contradicts the
  normal form, and an outside leaf contradicts the chamber;
- a zone's point has a point in one of the zone's charts with the same `(m, w)` up to a positive
  factor of `m`, and the zones' charts have lower rank: by induction, some leaf is a loop.
-/

namespace Nieuwland.HigherDimensions.Charts

open Matrix Pose

variable {P : Polytope 4} {D : ChartData}

/-- The induction on the rank: a point of the domain of a chart of the atlas whose mirror is in the
chamber, with `w ≠ 0` and `phi m w` in normal form, has a chain. -/
theorem hasAntipodalChain_of_inDomain (hD : D.Valid) (cert : ∀ j < D.atlasSize, RootOK P D j) :
    ∀ (n : ℕ) (k : ChartKind) (z : ChartPoint), k.rank = n → D.InAtlas k → D.InDomain k z →
      D.m k z ∈ D.chamber → k.w z ≠ 0 →
      (∀ g, P.IsSymmetry g → g.det = 1 →
        (phi (D.m k z) (k.w z) * g).trace ≤ (phi (D.m k z) (k.w z)).trace) →
      P.HasAntipodalChain (phi (D.m k z) (k.w z)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k z hn hk hz hm hw ht
  obtain ⟨j, hj, b, hroot, hb⟩ := D.exists_root hD hk hz hm
  rcases cert j hj k b hroot z hb with h | h | h | ⟨zone, hzone⟩
  · exact h
  · obtain ⟨g, hg, hdet, hlt⟩ := h (D.radiiPos_of_w_ne_zero hz hw)
    exact absurd (ht g hg hdet) (not_le.mpr hlt)
  · exact absurd hm h
  · obtain ⟨k', z', hrank, hk', hz', ⟨t, ht0, hmt⟩, hw'⟩ :=
      D.exists_handover hD hk hz hm hw hzone
    have hphi : phi (D.m k z) (k.w z) = phi (D.m k' z') (k'.w z') := by
      rw [hmt, hw', phi_smul_left ht0.ne']
    rw [hphi] at ht ⊢
    have hm' : D.m k' z' ∈ D.chamber := (D.smul_mem_chamber_iff ht0).mp (hmt ▸ hm)
    exact ih _ (hn ▸ hrank) k' z' rfl hk' hz' hm' (by rw [hw']; exact hw) ht

/-- **The cover.** If every root of the atlas is checked, every normal form `phi m w` with `w ≠ 0`
has an antipodal chain. -/
theorem hasAntipodalChain_phi (hD : D.Valid) (cert : ∀ j < D.atlasSize, RootOK P D j)
    {m : Fin 4 → ℝ} {w : Fin 3 → ℝ} (hm : m ∈ D.chamber) (hm0 : m 0 = 1) (hw : ∀ i, |w i| ≤ 1)
    (hw0 : w ≠ 0) (ht : ∀ g, P.IsSymmetry g → g.det = 1 → (phi m w * g).trace ≤ (phi m w).trace) :
    P.HasAntipodalChain (phi m w) := by
  obtain ⟨f, z, hz, hmz, hwz⟩ := ChartData.exists_polarPoint hD hm hm0 hw hw0
  subst hmz hwz
  exact hasAntipodalChain_of_inDomain hD cert _ (.polar f) z rfl trivial hz hm hw0 ht

/-! ## Examples -/

/-- Example: what a leaf claim gives at a point of its chart's domain where `w ≠ 0`, the mirror is
in the chamber, `phi m w` is in normal form and no zone contains the point: a chain (the trace and
outside alternatives are excluded). -/
example {k : ChartKind} {z : ChartPoint} (h : LeafClaim P D k z) (hz : D.InDomain k z)
    (hm : D.m k z ∈ D.chamber) (hw : k.w z ≠ 0)
    (ht : ∀ g, P.IsSymmetry g → g.det = 1 →
      (phi (D.m k z) (k.w z) * g).trace ≤ (phi (D.m k z) (k.w z)).trace)
    (hzone : ∀ zone, ¬ D.InZone zone k z) : P.HasAntipodalChain (phi (D.m k z) (k.w z)) := by
  rcases h with h | h | h | ⟨zone, h⟩
  · exact h
  · obtain ⟨g, hg, hdet, hlt⟩ := h (D.radiiPos_of_w_ne_zero hz hw)
    exact absurd (ht g hg hdet) (not_le.mpr hlt)
  · exact absurd hm h
  · exact absurd h (hzone zone)

/-- Example: a hand-over at a concrete point. The near-chart point
`(r, φ₁, φ₂, σ, v₁, v₂) = (1/16, 1/8, 1/2, 1/4, 0, 0)` lies in the corner zone (`φ₁ ≤ 1/4`,
`σ ≤ 1`); as `σ ≤ 4 φ₁`, the corner-near chart takes it over at `σ' = σ / φ₁ = 2`, with the same
`m` and the same `s = r σ = r φ₁ σ' = 1/64`: the same pose. -/
example (r : Fin 4) (e f : Fin 6) :
    D.InZone .corner (.ray r e f .near) ![1 / 16, 1 / 8, 1 / 2, 1 / 4, 0, 0] ∧
      D.m (.ray r e f .cornerNear) ![1 / 16, 1 / 8, 1 / 2, 2, 0, 0] =
        D.m (.ray r e f .near) ![1 / 16, 1 / 8, 1 / 2, 1 / 4, 0, 0] ∧
      (ChartKind.ray r e f .cornerNear).w ![1 / 16, 1 / 8, 1 / 2, 2, 0, 0] =
        (ChartKind.ray r e f .near).w ![1 / 16, 1 / 8, 1 / 2, 1 / 4, 0, 0] := by
  refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
  · norm_num [ChartData.zonePolys]
  · simp only [ChartKind.w, ChartKind.s, ChartKind.v, ChartKind.face]
    congr 1
    norm_num

end Nieuwland.HigherDimensions.Charts
