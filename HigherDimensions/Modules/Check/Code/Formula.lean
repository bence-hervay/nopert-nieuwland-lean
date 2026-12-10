import HigherDimensions.Modules.Charts.Code.Kinds

/-!
# The chart maps as generic formulas (run-time code, core only)

Every map a leaf check needs is written once, over any type `R` with `+`, `-`, `*`, negation and the
constants of `Consts`. The checker evaluates the formulas on exact polynomials (`Arith.Poly`, once
per chart kind), the proofs read them over `ℝ` (`Modules/Check/Formula.lean`), and evaluation at a
point commutes with every formula. The maps are those of the solver (`code/nopert4/src/chart.rs`):

- the mirror `m` and the Cayley vector `w` of each chart kind (`mOf`, `wOf`; over `ℝ` they are
  `ChartData.m` and `ChartKind.w` of `Modules/Charts/Maps.lean`), and `s = |w|∞` (`sOf`);
- the pose's numerator and denominator, `phi m w = phiNum m w / phiDen m w` (`phi_num`, `phi_den`);
- the chamber weights `λ(m)` (`lamOf`) and the zones' conditions (`zoneOf`);
- the witness data: the mirror normals (`normalsOf`) and the correction monomials (`corrOf`). These
  are untrusted (any values give a sound check); they equal the solver's so that its certificates
  pass.
-/

namespace Nieuwland.HigherDimensions.Check

open Charts

/-- The constants of the generic formulas: `int n` is the integer `n`, `dy n e` the dyadic number
`n * 2 ^ e`. -/
class Consts (R : Type) where
  int : Int → R
  dy : Int → Int → R

/-- The mirror normals of a body's zoom charts (`edge_normals`, `ray_normals` in chart.rs), integers
times `2 ^ exp`: per chamber edge, its crossing normals, each a list of terms `(v, d₀, d₁)` meaning
`u₀ ^ d₀ u₁ ^ d₁ v` in the edge's weights `u₀, u₁`; per chamber ray, its constant crossing normals.
-/
structure NormalTables where
  exp : Int
  edge : Fin 6 → List (List ((Fin 4 → Int) × Nat × Nat))
  ray : Fin 4 → List (Fin 4 → Int)

namespace Formula

variable {R : Type} [Add R] [Sub R] [Mul R] [Neg R] [Consts R]

/-- `1`. -/
@[inline] def one : R := Consts.int 1

/-! ## Quaternions and the pose -/

/-- The quaternion product in the basis `1, i, j, k`. -/
def qmul (a b : Fin 4 → R) : Fin 4 → R
  | 0 => a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3
  | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2
  | 2 => a 0 * b 2 + a 2 * b 0 + a 3 * b 1 - a 1 * b 3
  | 3 => a 0 * b 3 + a 3 * b 0 + a 1 * b 2 - a 2 * b 1

/-- `1 + w` for the pure quaternion `w`. -/
def onePlus (w : Fin 3 → R) : Fin 4 → R
  | 0 => one | 1 => w 0 | 2 => w 1 | 3 => w 2

/-- `1 - w`. -/
def oneMinus (w : Fin 3 → R) : Fin 4 → R
  | 0 => one | 1 => -w 0 | 2 => -w 1 | 3 => -w 2

/-- `-(1 + w) m`. -/
def phiLeft (m : Fin 4 → R) (w : Fin 3 → R) (i : Fin 4) : R := -qmul (onePlus w) m i

/-- `(1 - w) m`. -/
def phiRight (m : Fin 4 → R) (w : Fin 3 → R) : Fin 4 → R := qmul (oneMinus w) m

/-- `a * conj(e_j)` for the basis quaternion `e_j` (a signed permutation of `a`). -/
def mulConjBasis (a : Fin 4 → R) : Fin 4 → Fin 4 → R
  | 0 => a
  | 1 => fun | 0 => a 1 | 1 => -a 0 | 2 => -a 3 | 3 => a 2
  | 2 => fun | 0 => a 2 | 1 => a 3 | 2 => -a 0 | 3 => -a 1
  | 3 => fun | 0 => a 3 | 1 => -a 2 | 2 => a 1 | 3 => -a 0

/-- Entry `(i, j)` of the pose's numerator, given `L = -(1 + w) m` and `R = (1 - w) m`: coordinate
`i` of `L conj(e_j) R`. -/
@[inline] def phiNumOf (L Rt : Fin 4 → R) (i j : Fin 4) : R := qmul (mulConjBasis L j) Rt i

/-- **The pose's numerator** `N(m, w)`: column `j` is `-(1 + w) m conj(e_j) (1 - w) m`. -/
def phiNum (m : Fin 4 → R) (w : Fin 3 → R) (i j : Fin 4) : R :=
  phiNumOf (phiLeft m w) (phiRight m w) i j

/-- **The pose's denominator** `D(m, w) = |m|² (1 + |w|²)`. -/
def phiDen (m : Fin 4 → R) (w : Fin 3 → R) : R :=
  (m 0 * m 0 + m 1 * m 1 + m 2 * m 2 + m 3 * m 3) * (one + (w 0 * w 0 + w 1 * w 1 + w 2 * w 2))

/-! ## The chart maps -/

/-- Coordinate `i` of ray `k` of the chamber. -/
@[inline] def rayV (D : ChartData) (k i : Fin 4) : R := Consts.int (D.rays k i)

/-- The mirror of an edge chart (`ChartData.edgeM`). -/
def edgeM (D : ChartData) (e : Fin 6) (x ρ φ : R) (i : Fin 4) : R :=
  (one - x) * rayV D (edgeRayIds e 0) i + x * rayV D (edgeRayIds e 1) i +
    (ρ * (one - φ)) * rayV D (edgeRayIds e 2) i + (ρ * φ) * rayV D (edgeRayIds e 3) i

/-- The mirror of a ray chart (`ChartData.rayM`). -/
def rayM (D : ChartData) (r : Fin 4) (e : Fin 6) (ρ φ₁ φ₂ : R) (i : Fin 4) : R :=
  rayV D (rayRayIds r e 0) i + (ρ * (one - φ₁)) * rayV D (rayRayIds r e 1) i +
    (ρ * φ₁ * (one - φ₂)) * rayV D (rayRayIds r e 2) i +
    (ρ * φ₁ * φ₂) * rayV D (rayRayIds r e 3) i

/-- The spot blow-up's substitution (`spotSubs`). -/
def spotSubs (dir : Fin 8) (sigma : Nat) (z : Fin 6 → R) (i : Fin 6) : R :=
  let centre : R := if i = 3 then Consts.dy sigma (-2) else Consts.int 0
  if i = 2 then z 2
  else if i = (spotDirs dir).1 then centre + Consts.int (spotDirs dir).2 * z i
  else centre + z (spotDirs dir).1 * z i

/-- The sign of a cusp corner in `v₁` (`j = 0`) or `v₂` (`j = 1`). -/
def cornerSign (corner : Fin 4) (j : Fin 2) : R :=
  if corner.val / 2 ^ j.val % 2 = 1 then Consts.int (-1) else one

/-- The cusp blow-up's substitution (`cuspSubs`). -/
def cuspSubs (dir : Fin 4) (corner : Fin 4) (z : Fin 6 → R) (i : Fin 6) : R :=
  let off (j : Fin 6) : R := if j = cuspDirs dir then z j else z (cuspDirs dir) * z j
  match i with
  | 0 => off 0
  | 1 => off 1
  | 2 => z 2
  | 3 => z 3
  | 4 => cornerSign corner 0 * (one - off 4)
  | 5 => cornerSign corner 1 * (one - off 5)

/-- `s = |w|∞` at a chart point (`ChartKind.s`). -/
def sOf : ChartKind → (Fin 6 → R) → R
  | .polar _, z => z 3
  | .edge _ _ .near, z => z 1 * z 3
  | .edge _ _ .far, z => z 1
  | .ray _ _ _ .near, z => z 0 * z 3
  | .ray _ _ _ .far, z => z 0
  | .ray _ _ _ .cornerNear, z => z 0 * z 1 * z 3
  | .ray _ _ _ .cornerMid, z => z 0 * z 3
  | .ray _ _ _ (.spot dir sigma), z => spotSubs dir sigma z 0 * spotSubs dir sigma z 3
  | .ray _ _ _ (.cusp dir c), z => cuspSubs dir c z 0 * cuspSubs dir c z 3

/-- The cube-face coordinates `v₁, v₂` of `w / s` (`ChartKind.v`). -/
def vOf : ChartKind → (Fin 6 → R) → Fin 2 → R
  | .ray _ _ _ (.spot dir sigma), z => fun j => spotSubs dir sigma z (if j = 0 then 4 else 5)
  | .ray _ _ _ (.cusp dir c), z => fun j => cuspSubs dir c z (if j = 0 then 4 else 5)
  | _, z => fun j => z (if j = 0 then 4 else 5)

/-- The direction on face `f` of the cube (`faceDir`). -/
def faceDir (f : Fin 6) (v₁ v₂ : R) (i : Fin 3) : R :=
  if i = faceAxis f then Consts.int (faceSign f) else if i = faceOther f 0 then v₁ else v₂

/-- **The Cayley vector** `w = s c(v)` at a chart point (`ChartKind.w`). -/
def wOf (k : ChartKind) (z : Fin 6 → R) (i : Fin 3) : R :=
  sOf k z * faceDir k.face (vOf k z 0) (vOf k z 1) i

/-- **The mirror** `m` at a chart point (`ChartData.m`). -/
def mOf (D : ChartData) : ChartKind → (Fin 6 → R) → Fin 4 → R
  | .polar _, z => fun | 0 => one | 1 => z 0 | 2 => z 1 | 3 => z 2
  | .edge e _ .near, z => edgeM D e (z 0) (z 1) (z 2)
  | .edge e _ .far, z => edgeM D e (z 0) (z 1 * z 3) (z 2)
  | .ray r e _ .near, z => rayM D r e (z 0) (z 1) (z 2)
  | .ray r e _ .far, z => rayM D r e (z 0 * z 3) (z 1) (z 2)
  | .ray r e _ .cornerNear, z => rayM D r e (z 0) (z 1) (z 2)
  | .ray r e _ .cornerMid, z => rayM D r e (z 0) (z 3 * z 1) (z 2)
  | .ray r e _ (.spot dir sigma), z =>
    rayM D r e (spotSubs dir sigma z 0) (spotSubs dir sigma z 1) (spotSubs dir sigma z 2)
  | .ray r e _ (.cusp dir c), z =>
    rayM D r e (cuspSubs dir c z 0) (cuspSubs dir c z 3 * cuspSubs dir c z 1) (cuspSubs dir c z 2)

/-- The chamber weight `λ_k(m) = Σᵢ weights k i * mᵢ` (`ChartData.lam`). -/
def lamOf (D : ChartData) (m : Fin 4 → R) (k : Fin 4) : R :=
  Consts.int (D.weights k 0) * m 0 + Consts.int (D.weights k 1) * m 1 +
    Consts.int (D.weights k 2) * m 2 + Consts.int (D.weights k 3) * m 3

/-- The conditions of a zone at a chart point, each `≤ 0` in the zone (`ChartData.zonePolys`). -/
def zoneOf (D : ChartData) : Zone → ChartKind → (Fin 6 → R) → List R
  | .edge e, k, z =>
    let l (j : Fin 4) : R := lamOf D (mOf D k z) (edgeRayIds e j)
    [(l 0 + l 1) * Consts.dy 1 (-5) - l 1,
     l 1 - Consts.dy 31 (-5) * (l 0 + l 1),
     l 2 + l 3 - (l 0 + l 1) * Consts.dy 1 (-4),
     sOf k z - one]
  | .ray r, k, z =>
    let l (j : Fin 4) : R := lamOf D (mOf D k z) j
    [l 0 + l 1 + l 2 + l 3 - l r - l r * Consts.dy 1 (-3), sOf k z - one]
  | .spot sigma, k, z =>
    let φ₁ : R := match k with
      | .ray _ _ _ .cornerMid => z 3 * z 1
      | _ => z 1
    let ρ : R := Consts.dy 1 (-5)
    let c : R := Consts.dy sigma (-2)
    [z 0 - ρ, φ₁ - ρ, (z 3 - c) - ρ, -(z 3 - c) - ρ, z 4 - ρ, -z 4 - ρ, z 5 - ρ, -z 5 - ρ]
  | .corner, _, z => [z 1 - Consts.dy 1 (-2), z 3 - one]
  | .cusp c, _, z =>
    [z 0 - Consts.dy 1 (-4), z 1 - Consts.dy 1 (-4),
     -(cornerSign c 0 * z 4) + Consts.dy 15 (-4), -(cornerSign c 1 * z 5) + Consts.dy 15 (-4)]

/-- `zoneOf` from given chamber weights `lam j = λ_j(m)` (a chart kind's, computed once). -/
def zoneOfL (D : ChartData) (lam : Fin 4 → R) : Zone → ChartKind → (Fin 6 → R) → List R
  | .edge e, k, z =>
    let l (j : Fin 4) : R := lam (edgeRayIds e j)
    [(l 0 + l 1) * Consts.dy 1 (-5) - l 1,
     l 1 - Consts.dy 31 (-5) * (l 0 + l 1),
     l 2 + l 3 - (l 0 + l 1) * Consts.dy 1 (-4),
     sOf k z - one]
  | .ray r, k, z =>
    [lam 0 + lam 1 + lam 2 + lam 3 - lam r - lam r * Consts.dy 1 (-3), sOf k z - one]
  | zone, k, z => zoneOf D zone k z

/-! ## The witness data (untrusted) -/

/-- The patch whose maps a chart's are composed from (spot: the near patch, cusp: the corner-mid
patch), and the substitution into its variables. -/
def basePoint : ChartKind → (Fin 6 → R) → Fin 6 → R
  | .ray _ _ _ (.spot dir sigma), z => spotSubs dir sigma z
  | .ray _ _ _ (.cusp dir c), z => cuspSubs dir c z
  | _, z => z

/-- The weights `(u₀, u₁)` of the chamber edge's rays at a chart point (`uab` in `Chart::zoom`,
oriented as the edge), in the base patch's variables `y`. -/
def edgeWeights : ChartKind → (Fin 6 → R) → R × R
  | .polar _, _ => (one, one)
  | .edge _ _ _, y => (one - y 0, y 0)
  | .ray r e _ p, y =>
    let (ρ, φ₁) : R × R := match p with
      | .far => (y 0 * y 3, y 1)
      | .cornerMid | .cusp _ _ => (y 0, y 3 * y 1)
      | _ => (y 0, y 1)
    let b := ρ * (one - φ₁)
    if (edges e).1 = r then (one, b) else (b, one)

/-- `x ^ n` by repeated products (`1` for `n = 0`). -/
def npow (x : R) : Nat → R
  | 0 => one
  | n + 1 => npow x n * x

/-- **The mirror normals** (`ExactMaps::normals`): `m`, then the crossing normals of the chart's
edge (in its weights), then the constant ones of the chart's ray. -/
def normalsOf (D : ChartData) (T : NormalTables) (k : ChartKind) (z : Fin 6 → R) :
    List (Fin 4 → R) :=
  let crossing : List (Fin 4 → R) := match k with
    | .polar _ => []
    | .edge e _ _ | .ray _ e _ _ =>
      let (u₀, u₁) := edgeWeights k (basePoint k z)
      (T.edge e).map fun terms i => terms.foldl (fun acc (v, d₀, d₁) =>
        acc + Consts.dy (v i) T.exp * (npow u₀ d₀ * npow u₁ d₁)) (Consts.int 0)
  let rays : List (Fin 4 → R) := match k with
    | .ray r _ _ _ => (T.ray r).map fun v i => Consts.dy (v i) T.exp
    | _ => []
  mOf D k z :: (crossing ++ rays)

/-- The product of the variables in `bits` (bit `i` for `z i`). -/
def monomial (bits : Nat) (z : Fin 6 → R) : R :=
  (List.finRange 6).foldl (fun acc i => if bits / 2 ^ i.val % 2 = 1 then acc * z i else acc) one

/-- The bit set of a list of variables. -/
def bitsOf (vs : List (Fin 6)) : Nat := vs.foldl (fun acc i => acc + 2 ^ i.val) 0

/-- After the chart's own corrections (with their radius bit sets, `0` for none), the products of
every other nonempty set of radius variables, in the solver's order (`corr_sets`). -/
def withRadiusProducts (radius : List (Fin 6)) (own : List (R × Nat)) (z : Fin 6 → R) : List R :=
  let sets := (List.range (2 ^ radius.length)).drop 1
  let extra := sets.foldl (fun (acc : List (R × Nat)) set =>
    let bits := bitsOf ((List.range radius.length).filterMap fun i =>
      if set / 2 ^ i % 2 = 1 then radius[i]? else none)
    if acc.any (·.2 == bits) then acc else acc ++ [(monomial bits z, bits)]) own
  extra.map (·.1)

/-- **The correction monomials** (`ExactMaps::corr`), in the solver's order. In a spot chart `r`
is the monomial `z₀` (direction 0, sign +) or `z_k z₀`, and the other monomials are no radius
products; in a cusp chart `s = r z₃` is a product of radius variables unless `z₃` appears squared
(`kv = 3`). -/
def corrOf : ChartKind → (Fin 6 → R) → List R
  | .polar _, z => [z 3]
  | k@(.edge _ _ .near), z => withRadiusProducts k.radius [(z 1, 2), (z 1 * z 3, 10)] z
  | k@(.edge _ _ .far), z => withRadiusProducts k.radius [(z 1, 2)] z
  | k@(.ray _ _ _ .near), z => withRadiusProducts k.radius [(z 0, 1), (z 0 * z 3, 9)] z
  | k@(.ray _ _ _ .far), z => withRadiusProducts k.radius [(z 0, 1)] z
  | k@(.ray _ _ _ .cornerNear), z =>
    withRadiusProducts k.radius [(z 0, 1), (z 0 * z 1, 3), (z 0 * z 1 * z 3, 11)] z
  | k@(.ray _ _ _ .cornerMid), z => withRadiusProducts k.radius [(z 0, 1), (z 0 * z 3, 9)] z
  | k@(.ray _ _ _ (.spot dir sigma)), z =>
    let kv := (spotDirs dir).1
    let r := spotSubs dir sigma z 0
    let rBits := if kv = 0 then (if (spotDirs dir).2 = 1 then 1 else 0) else bitsOf [0, kv]
    let own := [(r, rBits), (sOf k z, 0), (r * z kv, 0), (z kv * z kv, 0)]
    let rest := (List.finRange 6).filter fun j => !(k.radius.contains j)
    withRadiusProducts k.radius own z ++ rest.map (fun j => z kv * z j) ++
      rest.map (fun j => r * z kv * z j)
  | k@(.ray _ _ _ (.cusp dir c)), z =>
    let kv := cuspDirs dir
    let r := cuspSubs dir c z 0
    let rBits := if kv = 0 then 1 else bitsOf [0, kv]
    let sBits := if kv = 0 then bitsOf [0, 3] else if kv = 3 then 0 else bitsOf [0, 3, kv]
    let own := [(r, rBits), (sOf k z, sBits), (r * z kv, 0), (z kv * z kv, 0)]
    let rest := (List.finRange 6).filter fun j => !(k.radius.contains j)
    withRadiusProducts k.radius own z ++ rest.map (fun j => z kv * z j) ++
      rest.map (fun j => r * z kv * z j)

end Formula

end Nieuwland.HigherDimensions.Check
