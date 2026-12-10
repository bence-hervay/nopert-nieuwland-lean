/-!
# Charts over a simplicial chamber: kinds, tables, domains and the atlas (core only)

The improper maps `Φ = phi m w` of `ℝ⁴` in normal form have their mirror `m` in the chamber of the
symmetry group, a cone over four rays, and `|w|∞ ≤ 1`. An atlas covers this set by charts: the polar
chart, blow-ups at the chamber's edges and rays (near and far patches, corner patches), and the
blow-ups of a body's own degenerate places (spot and cusp patches). This file holds the
combinatorics, for a body given by its `ChartData` (the rays, their inverse, the polar chart's
range, the spot and cusp places): the chart kinds and zones, every kind's domain box and radius
variables, and the atlas's root boxes in the order of the solver `code/nopert4` (`chart.rs`,
`run.rs`, notes/cell24/solver-plan.md section 4b). It is computable and imports only Lean core, so
compiled certificate checks use it; the real-number meaning is in `Modules/Charts/Maps.lean` and
`Modules/Charts/Claim.lean`.

A chart has six variables `z₀, …, z₅`; the last two are the cube-face coordinates `v₁, v₂` of
`w / s` (in the spot and cusp charts, their blow-up offsets).
-/

namespace Nieuwland.HigherDimensions.Charts

/-- The dyadic number `n / 2ᵏ`. -/
def dy (n : Int) (k : Nat) : Dyadic := .ofIntWithPrec n k

/-! ## Kinds -/

/-- The patches of an edge chart: near (`s = ρ σ`) and far (`ρ = s τ`). -/
inductive EdgePatch
  | near
  | far
  deriving DecidableEq, Repr

/-- The patches of a ray chart (`Patch` in chart.rs): near (`s = r σ`), far (`r = s τ`), corner near
(`s = r φ₁ σ'`), corner mid (`φ₁ = σ τ'`, `s = r σ`), the spot blow-ups of the near patch (face
`dir` of `spotDirs`, centre `σ₀ = sigma / 4`) and the cusp blow-ups of the corner-mid patch
(face `dir` of `cuspDirs`, cube corner `corner`). -/
inductive Patch
  | near
  | far
  | cornerNear
  | cornerMid
  | spot (dir : Fin 8) (sigma : Nat)
  | cusp (dir : Fin 4) (corner : Fin 4)
  deriving DecidableEq, Repr

/-- The kinds of chart (`ChartKind` in chart.rs): the polar chart on a face of the `w`-cube, the
blow-ups at the chamber's edges, and those at its rays (oriented by an edge through the ray). -/
inductive ChartKind
  | polar (face : Fin 6)
  | edge (edge face : Fin 6) (patch : EdgePatch)
  | ray (ray : Fin 4) (edge face : Fin 6) (patch : Patch)
  deriving DecidableEq, Repr

/-- The zones of the atlas (`Zone` in cell.rs): a cell inside a zone is handed to the zone's finer
charts. -/
inductive Zone
  | edge (edge : Fin 6)
  | ray (ray : Fin 4)
  | spot (sigma : Nat)
  | corner
  | cusp (corner : Fin 4)
  deriving DecidableEq, Repr

/-- The face of the `w`-cube a chart lives on. -/
def ChartKind.face : ChartKind → Fin 6
  | .polar f | .edge _ f _ | .ray _ _ f _ => f

/-! ## The chamber's edges -/

/-- The edges of the chamber as pairs of rays (`EDGES`; for the 24-cell
`np, ne, nt, pe, pt, et`). -/
def edges : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

/-- The rays of edge `e` (`edge_ray_ids`): its own `A, B`, then the other two `C, D` in order. -/
def edgeRayIds : Fin 6 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 3
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 3
  | 4, 0 => 1 | 4, 1 => 3 | 4, 2 => 0 | 4, 3 => 2
  | 5, 0 => 2 | 5, 1 => 3 | 5, 2 => 0 | 5, 3 => 1

/-- Whether ray `r` is an end of edge `e`. -/
def edgeHasRay (e : Fin 6) (r : Fin 4) : Bool :=
  (edges e).1 == r || (edges e).2 == r

/-- The rays of a ray chart (`ray_ray_ids`): `A = r`, `B` the other end of edge `e`, then the other
two in order. (Meaningful when `r` is an end of `e`, as in every chart of the atlas.) -/
def rayRayIds (r : Fin 4) (e : Fin 6) : Fin 4 → Fin 4 :=
  if (edges e).1 = r then edgeRayIds e
  else fun
    | 0 => edgeRayIds e 1
    | 1 => edgeRayIds e 0
    | 2 => edgeRayIds e 2
    | 3 => edgeRayIds e 3

/-! ## The faces of the `w`-cube

On face `f` the coordinate `faceAxis f = f / 2` of `w / s` is `faceSign f = ±1` (`+` for even `f`),
and the other two, in order, are `v₁, v₂`. -/

/-- The coordinate of `w` that is `± s` on face `f`. -/
def faceAxis (f : Fin 6) : Fin 3 := ⟨f.val / 2, by omega⟩

/-- The sign of that coordinate: `1` on the even faces, `-1` on the odd ones. -/
def faceSign (f : Fin 6) : Int := if f.val % 2 = 0 then 1 else -1

/-- The coordinates of `w` carrying `v₁` (`j = 0`) and `v₂` (`j = 1`) on face `f`. -/
def faceOther (f : Fin 6) (j : Fin 2) : Fin 3 :=
  match faceAxis f, j with
  | 0, 0 => 1 | 0, 1 => 2
  | 1, 0 => 0 | 1, 1 => 2
  | 2, 0 => 0 | 2, 1 => 1

/-! ## Spot and cusp blow-ups -/

/-- The faces of a spot blow-up (`SPOT_DIRS`): the near-patch variable at `± ρ`, and its sign. -/
def spotDirs : Fin 8 → Fin 6 × Int
  | 0 => (0, 1) | 1 => (1, 1) | 2 => (3, 1) | 3 => (3, -1)
  | 4 => (4, 1) | 5 => (4, -1) | 6 => (5, 1) | 7 => (5, -1)

/-- The radius of the spot blow-ups (`SPOT_RHO`). -/
def spotRho : Dyadic := dy 1 5

/-- The faces of a cusp blow-up (`CUSP_DIRS`): the corner-mid variable at `ρ`. -/
def cuspDirs : Fin 4 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5

/-- The radius of the cusp blow-ups (`CUSP_RHO`). -/
def cuspRho : Dyadic := dy 1 4

/-- A curve of first-order degeneracy of a ray's near patch (`SPOTS`): at ray `ray`, edge `edge`, on
the cube faces `faces`, the curve `r = φ₁ = 0`, `σ = sigma / 4`, `v = 0` (`φ₂` free). -/
structure SpotSpec where
  ray : Fin 4
  edge : Fin 6
  sigma : Nat
  faces : List (Fin 6)

/-- A cusp of a ray's corner-mid patch (`CUSPS`): at ray `ray`, edge `edge`, the corner `r = τ = 0`
with the rotation axis `± axis` (a vertex of the cube), seen on the three faces it lies on. -/
structure CuspSpec where
  ray : Fin 4
  edge : Fin 6
  axis : Fin 3 → Int

/-! ## A body's data -/

/-- What the atlas needs of a body: the chamber's rays (`rays k i`: coordinate `i` of ray `k`,
primitive integer vectors, first coordinates positive), their inverse (`weights`: the weights of `m`
on the rays are `Σᵢ weights k i * mᵢ`), the polar chart's range (`(a, b, c)` of `m = (1, a, b, c)`
in `[0, polarRange i / 8]`), and the body's spot and cusp places. -/
structure ChartData where
  rays : Fin 4 → Fin 4 → Int
  weights : Fin 4 → Fin 4 → Int
  polarRange : Fin 3 → Nat
  spots : List SpotSpec
  cusps : List CuspSpec

namespace ChartData

variable (D : ChartData)

/-- The spot (`sigma`) of a ray chart's ray, edge and face, if any (`spot_of`). -/
def spotOf (r : Fin 4) (e f : Fin 6) : Option Nat :=
  (D.spots.find? fun s => s.ray == r && s.edge == e && s.faces.contains f).map (·.sigma)

/-- The cusp corner of a ray chart's ray, edge and face, if any (`cusp_of`): of `± axis`, the one on
the face; bit 0 set for `v₁ = -1`, bit 1 for `v₂ = -1`. -/
def cuspOf (r : Fin 4) (e f : Fin 6) : Option (Fin 4) :=
  (D.cusps.find? fun c => c.ray == r && c.edge == e).map fun c =>
    let u : Fin 3 → Int := if c.axis (faceAxis f) == faceSign f then c.axis else fun i => -c.axis i
    (if u (faceOther f 0) < 0 then 1 else 0) + (if u (faceOther f 1) < 0 then 2 else 0)

/-! ## Domains, radius variables, zones -/

/-- The domain of a chart: per variable, its lower and upper end (`Chart::domain`). -/
def domain : ChartKind → Fin 6 → Dyadic × Dyadic
  | .polar _, i => match i with
    | 0 => (0, dy (D.polarRange 0) 3) | 1 => (0, dy (D.polarRange 1) 3)
    | 2 => (0, dy (D.polarRange 2) 3) | 3 => (0, 1) | 4 | 5 => (-1, 1)
  | .edge _ _ .near, i => match i with
    | 0 => (dy 1 5, dy 31 5) | 1 => (0, dy 1 4) | 2 => (0, 1) | 3 => (0, 4) | 4 | 5 => (-1, 1)
  | .edge _ _ .far, i => match i with
    | 0 => (dy 1 5, dy 31 5) | 1 => (0, 1) | 2 => (0, 1) | 3 => (0, dy 1 2) | 4 | 5 => (-1, 1)
  | .ray _ _ _ .near, i => match i with
    | 0 => (0, dy 1 3) | 1 => (0, dy 3 2) | 2 => (0, 1) | 3 => (0, 4) | 4 | 5 => (-1, 1)
  | .ray _ _ _ .far, i => match i with
    | 0 => (0, 1) | 1 => (0, dy 3 2) | 2 => (0, 1) | 3 => (0, dy 1 2) | 4 | 5 => (-1, 1)
  | .ray _ _ _ .cornerNear, i => match i with
    | 0 => (0, dy 1 3) | 1 => (0, dy 1 2) | 2 => (0, 1) | 3 => (0, 4) | 4 | 5 => (-1, 1)
  | .ray _ _ _ .cornerMid, i => match i with
    | 0 => (0, dy 1 3) | 1 => (0, dy 1 2) | 2 => (0, 1) | 3 => (0, 1) | 4 | 5 => (-1, 1)
  | .ray _ _ _ (.spot dir _), i =>
    if i = (spotDirs dir).1 then (0, spotRho) else if i.val ≤ 2 then (0, 1) else (-1, 1)
  | .ray _ _ _ (.cusp dir _), i => if i = cuspDirs dir then (0, cuspRho) else (0, 1)

/-- Whether a zone applies to a chart (the arms of `zone_polys`): edge zones to polar charts, ray
zones to polar and edge charts, spot zones to the near and corner-mid patches of their ray, edge and
face, the corner zone to near patches, cusp zones to the corner-mid patches of their ray, edge and
face. -/
def zoneApplies : Zone → ChartKind → Bool
  | .edge _, .polar _ => true
  | .ray _, .polar _ | .ray _, .edge _ _ _ => true
  | .spot sigma, .ray r e f .near | .spot sigma, .ray r e f .cornerMid =>
    D.spotOf r e f == some sigma
  | .corner, .ray _ _ _ .near => true
  | .cusp c, .ray r e f .cornerMid => D.cuspOf r e f == some c
  | _, _ => false

end ChartData

/-- The radius variables of a chart (`Chart::radius`): those a cell's inequalities may be divided
by, all `≥ 0` on the domain, and all `> 0` wherever `w ≠ 0`. -/
def ChartKind.radius : ChartKind → List (Fin 6)
  | .polar _ => [3]
  | .edge _ _ .near => [1, 3]
  | .edge _ _ .far => [1]
  | .ray _ _ _ .near => [0, 3]
  | .ray _ _ _ .far => [0]
  | .ray _ _ _ .cornerNear => [0, 1, 3]
  | .ray _ _ _ .cornerMid => [0, 3]
  | .ray _ _ _ (.spot dir _) => if (spotDirs dir).1 = 0 then [0] else [0, (spotDirs dir).1]
  | .ray _ _ _ (.cusp dir _) => match dir with
    | 0 => [0, 3] | 1 => [0, 1, 3] | 2 => [0, 3, 4] | 3 => [0, 3, 5]

/-- The rank of a chart in the hand-over order: a zone of a chart hands its cells to charts of lower
rank (polar to edge and ray, edge to ray, ray near to corner and spot, corner mid to spot and
cusp). -/
def ChartKind.rank : ChartKind → Nat
  | .polar _ => 4
  | .edge _ _ _ => 3
  | .ray _ _ _ .near | .ray _ _ _ .far => 2
  | .ray _ _ _ .cornerNear | .ray _ _ _ .cornerMid => 1
  | .ray _ _ _ (.spot _ _) | .ray _ _ _ (.cusp _ _) => 0

/-! ## Boxes and the atlas -/

/-- A box of chart coordinates, `lo i ≤ zᵢ ≤ hi i`. -/
structure Box where
  lo : Fin 6 → Dyadic
  hi : Fin 6 → Dyadic

namespace ChartData

variable (D : ChartData)

/-- The index triple `(a, b, c)` of a polar cell. -/
def cell3 (a b c : Nat) : Fin 3 → Nat
  | 0 => a | 1 => b | 2 => c

/-- Whether the polar cell `(a, b, c) ∈ [i/8, (i+1)/8]` meets the chamber: no chamber weight
`λ_k(1, a, b, c) = Σⱼ weights k j * mⱼ` is negative on the whole cell (its largest value, eight
times, is an integer at a corner of the cell). -/
def polarCellMeetsChamber (i : Fin 3 → Nat) : Bool :=
  (List.finRange 4).all fun k =>
    let top (j : Fin 3) : Int :=
      D.weights k j.succ * ((i j : Int) + if 0 < D.weights k j.succ then 1 else 0)
    0 ≤ 8 * D.weights k 0 + top 0 + top 1 + top 2

/-- The cells `(a, b, c)` (of width `1/8`) of the polar chart's initial tiling that meet the
chamber, in the solver's order (`polar_roots`: a cell is dropped iff some chamber inequality fails
on all of it). -/
def polarCells : List (Fin 3 → Nat) :=
  (List.range (D.polarRange 0)).flatMap fun a => (List.range (D.polarRange 1)).flatMap fun b =>
    (List.range (D.polarRange 2)).filterMap fun c =>
      if D.polarCellMeetsChamber (cell3 a b c) then some (cell3 a b c) else none

/-- The number of polar root boxes per face: each cell split into 8 in `s` and 2 × 2 in `v`. -/
def polarRootsPerFace : Nat := 32 * D.polarCells.length

/-- Polar root box `q` of a face (`polar_roots`): `(a, b, c)` in cell `q / 32`, `s` in
`[i/8, (i+1)/8]` for `i = q % 32 / 4`, `v` in a quadrant of `[-1, 1]²`. -/
def polarBox (q : Nat) : Box :=
  let c := D.polarCells.getD (q / 32) fun _ => 0
  let i : Fin 6 → Nat := fun
    | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => q % 32 / 4 | 4 => q % 4 / 2 | 5 => q % 2
  { lo := fun k => if k.val < 4 then dy (i k) 3 else (i k : Dyadic) - 1
    hi := fun k => if k.val < 4 then dy (i k + 1) 3 else (i k : Dyadic) }

/-- The zoom charts in the solver's order (`zoom_charts`): per edge its near and far patches, per
ray and edge through it the near, far, corner-near and corner-mid patches (each on the 6 faces), per
spot its 8 directions on its faces, then per cusp its 4 directions on every face. -/
def zoomCharts : List ChartKind :=
  ((List.finRange 6).flatMap fun e => [EdgePatch.near, .far].flatMap fun p =>
      (List.finRange 6).map fun f => ChartKind.edge e f p) ++
  ((List.finRange 4).flatMap fun r => ((List.finRange 6).filter (edgeHasRay · r)).flatMap fun e =>
      [Patch.near, .far, .cornerNear, .cornerMid].flatMap fun p =>
        (List.finRange 6).map fun f => ChartKind.ray r e f p) ++
  (D.spots.flatMap fun s => (List.finRange 8).flatMap fun d =>
      s.faces.map fun f => ChartKind.ray s.ray s.edge f (.spot d s.sigma)) ++
  (D.cusps.flatMap fun c => (List.finRange 6).flatMap fun f =>
      match D.cuspOf c.ray c.edge f with
      | some k => (List.finRange 4).map fun d => ChartKind.ray c.ray c.edge f (.cusp d k)
      | none => [])

end ChartData

/-- The base-2 logarithm of the number of root boxes per variable of a zoom chart (`ZOOM_SPLITS`:
4, 4, 4, 4, 2, 2). -/
def zoomSplitLog : Fin 6 → Nat
  | 0 | 1 | 2 | 3 => 2
  | 4 | 5 => 1

/-- Digit `i` of a zoom root box's index `q < 1024` in the mixed radix of `ZOOM_SPLITS` (variable 0
most significant). -/
def zoomDigit (q : Nat) : Fin 6 → Nat
  | 0 => q / 256 % 4 | 1 => q / 64 % 4 | 2 => q / 16 % 4 | 3 => q / 4 % 4
  | 4 => q / 2 % 2 | 5 => q % 2

namespace ChartData

variable (D : ChartData)

/-- Zoom root box `q` of a chart (`zoom_roots`): the cell `zoomDigit q i` of the domain's split of
variable `i` into `2 ^ zoomSplitLog i` equal parts. -/
def zoomBox (k : ChartKind) (q : Nat) : Box where
  lo i := (D.domain k i).1 +
    ((D.domain k i).2 - (D.domain k i).1) * dy (zoomDigit q i) (zoomSplitLog i)
  hi i := (D.domain k i).1 +
    ((D.domain k i).2 - (D.domain k i).1) * dy (zoomDigit q i + 1) (zoomSplitLog i)

/-- The number of root boxes of the atlas. -/
def atlasSize : Nat := 6 * D.polarRootsPerFace + 1024 * D.zoomCharts.length

/-- **The atlas** (`atlas_roots`): root `j` is a chart kind and a box. First the polar root boxes of
each face, then 1,024 per zoom chart in the order of `zoomCharts`. -/
def atlasRoot (j : Nat) : Option (ChartKind × Box) :=
  if j < 6 * D.polarRootsPerFace then
    some (.polar (Fin.ofNat 6 (j / D.polarRootsPerFace)), D.polarBox (j % D.polarRootsPerFace))
  else
    let q := j - 6 * D.polarRootsPerFace
    (D.zoomCharts[q / 1024]?).map fun k => (k, D.zoomBox k (q % 1024))

end ChartData

end Nieuwland.HigherDimensions.Charts
