import HigherDimensions.Modules.Charts.Handover.Chamber
import HigherDimensions.Modules.Charts.Handover.Corner
import HigherDimensions.Modules.Charts.Handover.Spot
import HigherDimensions.Modules.Charts.Handover.Cusp

/-!
# Zone hand-overs

Every point of a zone that applies to its chart, with its mirror in the chamber and `w ≠ 0`, is
taken over by a chart of the atlas of lower rank (`ChartData.exists_handover`): the edge and ray
zones by the edge and ray charts (`Handover/Chamber`), the corner zone by the corner charts
(`Handover/Corner`), the spot and cusp zones by their blow-ups (`Handover/Spot`, `Handover/Cusp`).
-/

namespace Nieuwland.HigherDimensions.Charts

namespace ChartData

variable (D : ChartData)

/-- **Zone hand-over.** -/
theorem exists_handover (hD : D.Valid) {zone : Zone} {k : ChartKind} {z : ChartPoint}
    (hk : D.InAtlas k) (hz : D.InDomain k z) (hm : D.m k z ∈ D.chamber) (hw : k.w z ≠ 0)
    (hzone : D.InZone zone k z) : ∃ k' z', D.HandsOver k z k' z' := by
  have happ := hzone.1
  cases zone with
  | edge e =>
    cases k with
    | polar f => exact exists_handover_edge hD hz hm hw hzone
    | _ => simp [zoneApplies] at happ
  | ray r =>
    cases k with
    | polar f => exact exists_handover_ray_polar hD hz hm hw hzone
    | edge e f p => exact exists_handover_ray_edge hD hz hm hw hzone
    | ray => simp [zoneApplies] at happ
  | spot sigma =>
    cases k with
    | ray r e f p =>
      cases p with
      | near => exact D.exists_handover_spot_near hz hw hzone
      | cornerMid => exact D.exists_handover_spot_cornerMid hz hw hzone
      | _ => simp [zoneApplies] at happ
    | _ => simp [zoneApplies] at happ
  | corner =>
    cases k with
    | ray r e f p =>
      cases p with
      | near => exact D.exists_handover_corner hk hz hw hzone
      | _ => simp [zoneApplies] at happ
    | _ => simp [zoneApplies] at happ
  | cusp c =>
    cases k with
    | ray r e f p =>
      cases p with
      | cornerMid => exact D.exists_handover_cusp hz hw hzone
      | _ => simp [zoneApplies] at happ
    | _ => simp [zoneApplies] at happ

end ChartData

end Nieuwland.HigherDimensions.Charts
