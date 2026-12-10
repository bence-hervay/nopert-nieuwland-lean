import HigherDimensions.Modules.Charts.Code.Kinds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The chart maps

Every chart maps a point `z ∈ ℝ⁶` of its domain to a pair `(m, w)`: a homogeneous `m ∈ ℝ⁴` (the
mirror, up to a positive factor) and the Cayley vector `w ∈ ℝ³`, and so to the improper map
`Pose.phi m w` (notes/cell24/solver-plan.md section 4b, `ExactMaps` in `code/nopert4/src/chart.rs`).

- `m` is a combination of the chamber's rays (`rayVec`): `(1, a, b, c)` in the polar chart,
  `(1 - x) A + x B + ρ ((1 - φ) C + φ D)` in the edge charts (`edgeM`), and
  `A + r ((1 - φ₁) B + φ₁ ((1 - φ₂) C + φ₂ D))` in the ray charts (`rayM`).
- `w = s c(v)` with `c(v)` on a face of the unit cube (`faceW`), `s = |w|∞` a product of radius
  variables (`ChartKind.s`).
- The spot and cusp charts are the near and corner-mid ray charts composed with the blow-up
  substitutions `spotSubs` and `cuspSubs`.

Also here: the chamber (`lam`, `chamber`), the domain and box conditions, the radius condition, and
the zones' conditions (`zonePolys`, `zone_polys` in `code/nopert4/src/cell.rs`: a point is in a zone
when each is `≤ 0`).
-/

namespace Nieuwland.HigherDimensions.Charts

noncomputable section

/-- A point of a chart: six real coordinates. -/
abbrev ChartPoint := Fin 6 → ℝ

/-! ## The chamber -/

namespace ChartData

variable (D : ChartData)

/-- Ray `k` of the chamber as a vector of `ℝ⁴`. -/
def rayVec (k : Fin 4) : Fin 4 → ℝ := fun i => (D.rays k i : ℝ)

/-- The weights of `m` on the chamber's rays: `m = Σₖ lam m k • rayVec k` (when `weights` is the
inverse of `rays`). -/
def lam (m : Fin 4 → ℝ) (k : Fin 4) : ℝ := ∑ i, (D.weights k i : ℝ) * m i

/-- The closed **chamber**: the cone over the rays, where every weight is `≥ 0`. -/
def chamber : Set (Fin 4 → ℝ) := {m | ∀ k, 0 ≤ D.lam m k}

/-- The conditions on a body's data that the cover uses: `weights` is the inverse of `rays`, every
ray has a positive first coordinate, and the polar chart's range contains the chamber's section
`m₀ = 1` (each ray `k` has `0 ≤ 8 (rays k i) ≤ polarRange (i - 1) * rays k 0` for `i ≥ 1`, and the
range is not empty). -/
structure Valid : Prop where
  inverse : ∀ i j : Fin 4, ∑ k, D.rays k i * D.weights k j = if i = j then 1 else 0
  rays_pos : ∀ k, 1 ≤ D.rays k 0
  polar : ∀ k (i : Fin 3), 0 ≤ D.rays k i.succ ∧ 8 * D.rays k i.succ ≤ D.polarRange i * D.rays k 0
  polarRange_pos : ∀ i, 0 < D.polarRange i

/-- The mirror of an edge chart of edge `e` (rays `A, B; C, D`):
`(1 - x) A + x B + ρ (1 - φ) C + ρ φ D`. -/
def edgeM (e : Fin 6) (x ρ φ : ℝ) : Fin 4 → ℝ :=
  (1 - x) • D.rayVec (edgeRayIds e 0) + x • D.rayVec (edgeRayIds e 1) +
    (ρ * (1 - φ)) • D.rayVec (edgeRayIds e 2) + (ρ * φ) • D.rayVec (edgeRayIds e 3)

/-- The mirror of a ray chart of ray `r` and edge `e` (rays `A = r, B; C, D`):
`A + ρ (1 - φ₁) B + ρ φ₁ (1 - φ₂) C + ρ φ₁ φ₂ D`. -/
def rayM (r : Fin 4) (e : Fin 6) (ρ φ₁ φ₂ : ℝ) : Fin 4 → ℝ :=
  D.rayVec (rayRayIds r e 0) + (ρ * (1 - φ₁)) • D.rayVec (rayRayIds r e 1) +
    (ρ * φ₁ * (1 - φ₂)) • D.rayVec (rayRayIds r e 2) + (ρ * φ₁ * φ₂) • D.rayVec (rayRayIds r e 3)

end ChartData

/-! ## The cube faces and the blow-ups -/

/-- The direction `c(v)` on face `f` of the cube: `±1` in coordinate `faceAxis f`, `v₁` and `v₂` in
the other two. -/
def faceDir (f : Fin 6) (v₁ v₂ : ℝ) : Fin 3 → ℝ := fun i =>
  if i = faceAxis f then (faceSign f : ℝ) else if i = faceOther f 0 then v₁ else v₂

/-- `w = s c(v)` on face `f`. -/
def faceW (f : Fin 6) (s v₁ v₂ : ℝ) : Fin 3 → ℝ := s • faceDir f v₁ v₂

/-- Example: on face `2` (`w₁ = +s`) the other coordinates are `w₀ = s v₁` and `w₂ = s v₂`. -/
example : faceW 2 (1 / 2) (1 / 4) (-1 / 4) = ![1 / 8, 1 / 2, -1 / 8] := by
  have ha : faceAxis 2 = 1 := by decide
  have hs : faceSign 2 = 1 := by decide
  have h0 : faceOther 2 0 = 0 := by decide
  ext i
  fin_cases i <;> norm_num [faceW, faceDir, ha, hs, h0]

/-- The sign of the cusp corner `corner` in `v₁` (`j = 0`) or `v₂` (`j = 1`): `-1` if bit `j` of
`corner` is set. -/
def cornerSign (corner : Fin 4) (j : Fin 2) : ℝ :=
  if corner.val / 2 ^ j.val % 2 = 1 then -1 else 1

/-- The spot blow-up (`Chart::spot`): the near patch's variables `(r, φ₁, φ₂, σ, v₁, v₂)` in terms
of the spot chart's. With `(k, ±) = spotDirs dir` and the centre `σ₀ = sigma / 4` in slot 3:
slot `k` is `centre ± ρ` (`ρ = z k`), slot 2 is `φ₂`, every other slot `j` is `centre + ρ d_j`
(`d_j = z j`). -/
def spotSubs (dir : Fin 8) (sigma : ℕ) (z : ChartPoint) (i : Fin 6) : ℝ :=
  let centre : ℝ := if i = 3 then (sigma : ℝ) / 4 else 0
  if i = 2 then z 2
  else if i = (spotDirs dir).1 then centre + ((spotDirs dir).2 : ℝ) * z i
  else centre + z (spotDirs dir).1 * z i

/-- The cusp blow-up (`Chart::cusp`): the corner-mid patch's variables `(r, τ, φ₂, σ, v₁, v₂)` in
terms of the cusp chart's. With `k = cuspDirs dir`, the offsets `(r, τ, 1 - |v₁|, 1 - |v₂|)` are
`ρ = z k` in slot `k` and `ρ d_j` (`d_j = z j`) in the others; `v_j = c_j (1 - offset)` with
`c_j = cornerSign`. -/
def cuspSubs (dir : Fin 4) (corner : Fin 4) (z : ChartPoint) (i : Fin 6) : ℝ :=
  let off (j : Fin 6) : ℝ := if j = cuspDirs dir then z j else z (cuspDirs dir) * z j
  match i with
  | 0 => off 0
  | 1 => off 1
  | 2 => z 2
  | 3 => z 3
  | 4 => cornerSign corner 0 * (1 - off 4)
  | 5 => cornerSign corner 1 * (1 - off 5)

/-! ## The maps of each chart -/

/-- The distance `s = |w|∞` to the mirror family at a chart point (`Chart::s`). -/
def ChartKind.s : ChartKind → ChartPoint → ℝ
  | .polar _, z => z 3
  | .edge _ _ .near, z => z 1 * z 3
  | .edge _ _ .far, z => z 1
  | .ray _ _ _ .near, z => z 0 * z 3
  | .ray _ _ _ .far, z => z 0
  | .ray _ _ _ .cornerNear, z => z 0 * z 1 * z 3
  | .ray _ _ _ .cornerMid, z => z 0 * z 3
  | .ray _ _ _ (.spot dir sigma), z => spotSubs dir sigma z 0 * spotSubs dir sigma z 3
  | .ray _ _ _ (.cusp dir c), z => cuspSubs dir c z 0 * cuspSubs dir c z 3

/-- The cube-face coordinates `v₁, v₂` of `w / s` at a chart point. -/
def ChartKind.v : ChartKind → ChartPoint → Fin 2 → ℝ
  | .ray _ _ _ (.spot dir sigma), z => ![spotSubs dir sigma z 4, spotSubs dir sigma z 5]
  | .ray _ _ _ (.cusp dir c), z => ![cuspSubs dir c z 4, cuspSubs dir c z 5]
  | _, z => ![z 4, z 5]

/-- The Cayley vector `w = s c(v)` at a chart point (`ExactMaps::w`). -/
def ChartKind.w (k : ChartKind) (z : ChartPoint) : Fin 3 → ℝ :=
  faceW k.face (k.s z) (k.v z 0) (k.v z 1)

/-- Example: on face `0` a polar chart point `(a, b, c, s, v₁, v₂)` has `w = s (1, v₁, v₂)`. -/
example (z : ChartPoint) : (ChartKind.polar 0).w z = ![z 3, z 3 * z 4, z 3 * z 5] := by
  have ha : faceAxis 0 = 0 := by decide
  have hs : faceSign 0 = 1 := by decide
  have h1 : faceOther 0 0 = 1 := by decide
  ext i
  fin_cases i <;> simp [ChartKind.w, ChartKind.s, ChartKind.v, ChartKind.face, faceW, faceDir,
    ha, hs, h1]

namespace ChartData

variable (D : ChartData)

/-- The homogeneous mirror `m` at a chart point (`ExactMaps::m`). -/
def m : ChartKind → ChartPoint → Fin 4 → ℝ
  | .polar _, z => ![1, z 0, z 1, z 2]
  | .edge e _ .near, z => D.edgeM e (z 0) (z 1) (z 2)
  | .edge e _ .far, z => D.edgeM e (z 0) (z 1 * z 3) (z 2)
  | .ray r e _ .near, z => D.rayM r e (z 0) (z 1) (z 2)
  | .ray r e _ .far, z => D.rayM r e (z 0 * z 3) (z 1) (z 2)
  | .ray r e _ .cornerNear, z => D.rayM r e (z 0) (z 1) (z 2)
  | .ray r e _ .cornerMid, z => D.rayM r e (z 0) (z 3 * z 1) (z 2)
  | .ray r e _ (.spot dir sigma), z =>
    D.rayM r e (spotSubs dir sigma z 0) (spotSubs dir sigma z 1) (spotSubs dir sigma z 2)
  | .ray r e _ (.cusp dir c), z =>
    D.rayM r e (cuspSubs dir c z 0) (cuspSubs dir c z 3 * cuspSubs dir c z 1) (cuspSubs dir c z 2)

/-- The spot charts are the near chart composed with `spotSubs`. -/
theorem m_spot (r : Fin 4) (e f : Fin 6) (dir : Fin 8) (sigma : ℕ) (z : ChartPoint) :
    D.m (.ray r e f (.spot dir sigma)) z = D.m (.ray r e f .near) (spotSubs dir sigma z) :=
  rfl

/-- The cusp charts are the corner-mid chart composed with `cuspSubs`. -/
theorem m_cusp (r : Fin 4) (e f : Fin 6) (dir c : Fin 4) (z : ChartPoint) :
    D.m (.ray r e f (.cusp dir c)) z = D.m (.ray r e f .cornerMid) (cuspSubs dir c z) :=
  rfl

/-- Example: a polar chart point `(a, b, c, s, v₁, v₂)` has the mirror `m = (1, a, b, c)`. -/
example (z : ChartPoint) (f : Fin 6) : D.m (.polar f) z = ![1, z 0, z 1, z 2] := rfl

/-- Example: at `x = ρ = 0` an edge chart sits on the edge's first ray, and at `ρ = 0` a ray chart
on its ray. -/
example (e : Fin 6) (φ : ℝ) : D.edgeM e 0 0 φ = D.rayVec (edgeRayIds e 0) := by
  funext i
  simp [edgeM]

example (r : Fin 4) (e : Fin 6) (φ₁ φ₂ : ℝ) : D.rayM r e 0 φ₁ φ₂ = D.rayVec (rayRayIds r e 0) := by
  funext i
  simp [rayM]

end ChartData

theorem ChartKind.w_spot (r : Fin 4) (e f : Fin 6) (dir : Fin 8) (sigma : ℕ) (z : ChartPoint) :
    (ChartKind.ray r e f (.spot dir sigma)).w z =
      (ChartKind.ray r e f .near).w (spotSubs dir sigma z) :=
  rfl

theorem ChartKind.w_cusp (r : Fin 4) (e f : Fin 6) (dir c : Fin 4) (z : ChartPoint) :
    (ChartKind.ray r e f (.cusp dir c)).w z =
      (ChartKind.ray r e f .cornerMid).w (cuspSubs dir c z) :=
  rfl

/-! ## Domains, boxes, radii -/

/-- `z` lies in the (closed) box. -/
def Box.Mem (b : Box) (z : ChartPoint) : Prop :=
  ∀ i, ((b.lo i).toRat : ℝ) ≤ z i ∧ z i ≤ ((b.hi i).toRat : ℝ)

/-- The radius variables are positive at `z` (wherever `w ≠ 0` on the domain). -/
def ChartKind.RadiiPos (k : ChartKind) (z : ChartPoint) : Prop :=
  ∀ i ∈ k.radius, 0 < z i

namespace ChartData

variable (D : ChartData)

/-- `z` lies in the chart's (closed) domain. -/
def InDomain (k : ChartKind) (z : ChartPoint) : Prop :=
  ∀ i, ((D.domain k i).1.toRat : ℝ) ≤ z i ∧ z i ≤ ((D.domain k i).2.toRat : ℝ)

/-! ## Zones -/

/-- The conditions of a zone at a chart point (`zone_polys`): the point is in the zone when every
one is `≤ 0` (and the zone applies to the chart, `zoneApplies`). With `λ = lam m` and `s = |w|∞`:
- edge `e` (rays `A, B; C, D`): `λ_B / (λ_A + λ_B) ∈ [1/32, 31/32]`,
  `(λ_C + λ_D) / (λ_A + λ_B) ≤ 1/16`, `s ≤ 1`;
- ray `r`: the other weights sum to at most `λ_r / 8`, `s ≤ 1`;
- spot `sigma` (near or corner-mid chart, `φ₁ = τ σ` in the latter): `r, φ₁ ≤ 1/32`,
  `|σ - sigma/4| ≤ 1/32`, `|v₁|, |v₂| ≤ 1/32`;
- corner (near chart): `φ₁ ≤ 1/4`, `σ ≤ 1`;
- cusp `c` (corner-mid chart): `r, τ ≤ 1/16`, `1 - c₁ v₁ ≤ 1/16`, `1 - c₂ v₂ ≤ 1/16`. -/
def zonePolys : Zone → ChartKind → List (ChartPoint → ℝ)
  | .edge e, k =>
    let l (z : ChartPoint) (j : Fin 4) : ℝ := D.lam (D.m k z) (edgeRayIds e j)
    [fun z => (l z 0 + l z 1) / 32 - l z 1,
     fun z => l z 1 - 31 / 32 * (l z 0 + l z 1),
     fun z => l z 2 + l z 3 - (l z 0 + l z 1) / 16,
     fun z => k.s z - 1]
  | .ray r, k =>
    [fun z => (∑ j, D.lam (D.m k z) j) - D.lam (D.m k z) r - D.lam (D.m k z) r / 8,
     fun z => k.s z - 1]
  | .spot sigma, k =>
    let φ₁ (z : ChartPoint) : ℝ := match k with
      | .ray _ _ _ .cornerMid => z 3 * z 1
      | _ => z 1
    [fun z => z 0 - 1 / 32, fun z => φ₁ z - 1 / 32,
     fun z => (z 3 - (sigma : ℝ) / 4) - 1 / 32, fun z => -(z 3 - (sigma : ℝ) / 4) - 1 / 32,
     fun z => z 4 - 1 / 32, fun z => -z 4 - 1 / 32,
     fun z => z 5 - 1 / 32, fun z => -z 5 - 1 / 32]
  | .corner, _ => [fun z => z 1 - 1 / 4, fun z => z 3 - 1]
  | .cusp c, _ =>
    [fun z => z 0 - 1 / 16, fun z => z 1 - 1 / 16,
     fun z => -(cornerSign c 0 * z 4) + 15 / 16, fun z => -(cornerSign c 1 * z 5) + 15 / 16]

/-- `z` lies in `zone`, which applies to the chart `k`. -/
def InZone (zone : Zone) (k : ChartKind) (z : ChartPoint) : Prop :=
  D.zoneApplies zone k = true ∧ ∀ p ∈ D.zonePolys zone k, p z ≤ 0

/-- Example: the corner zone of a ray's near chart is `φ₁ ≤ 1/4`, `σ ≤ 1`. -/
example (r : Fin 4) (e f : Fin 6) (z : ChartPoint) :
    D.InZone .corner (.ray r e f .near) z ↔ z 1 ≤ 1 / 4 ∧ z 3 ≤ 1 := by
  simp [InZone, zoneApplies, zonePolys]

/-- The charts of the atlas: the polar and edge charts, the near, far and corner charts of a ray and
an edge through it, and the spot and cusp charts of the body's spots and cusps. -/
def InAtlas : ChartKind → Prop
  | .polar _ => True
  | .edge _ _ _ => True
  | .ray r e _ .near | .ray r e _ .far | .ray r e _ .cornerNear | .ray r e _ .cornerMid =>
    edgeHasRay e r = true
  | .ray r e f (.spot _ sigma) => D.spotOf r e f = some sigma
  | .ray r e f (.cusp _ c) => D.cuspOf r e f = some c

end ChartData

end

end Nieuwland.HigherDimensions.Charts
