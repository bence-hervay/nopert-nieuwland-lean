import HigherDimensions.Modules.Arith.Code.Poly
import HigherDimensions.Modules.Charts.Code.Kinds
import HigherDimensions.Modules.Check.Code.Body
import HigherDimensions.Modules.Check.Code.Cert
import HigherDimensions.Modules.Check.Code.Formula
import HigherDimensions.Modules.Pose.Code.SymmetryTable

/-!
# The check of a root's tree (core only, exact arithmetic)

A root of chart kind `k` with box `b` and tree `t` is checked by `checkRoot`: the chart's maps as
exact polynomials (`Formula` over `Poly`), shifted to the root box in every variable except the
radius variables of `k` (those stay `z_r ∈ [lo_r, hi_r]`, `lo_r ≥ 0`), carried down the tree by
halvings, and at every leaf its proof checked by bounds on the cell:

- **loop**: per link (consecutive facets `f, g` and their triangle `a < b < c`), the witness's
  weights `μ_k` and `E` (`weights`), segment ends `> 0`, `μ_k ≥ 0` where they are not exact
  constants, and per vertex `p` of `P` the row `F_p = Σ_i p_i X_i - D E ≤ 0` with
  `X_i = Σ_k μ_k (N q_k)_i`;
- **trace**: `tr (N g) - tr N > 0` for the proper symmetry `g`;
- **outside**: some chamber weight `λ_j(m) < 0`; **covered**: every condition of the zone `≤ 0`.

A polynomial that must be `≤ 0`, `≥ 0` or `> 0` is first divided by every power of a radius
variable at which its low part is exactly zero (`divideOut`: `F = z_r^k F'` with `z_r ≥ 0`), then
bounded crudely (`Poly.crudeUpper`: the non-radius variables on `[-1, 1]`, each radius variable in
its interval, term by term) and, if that does not settle it, shifted in the radius variables too and
bounded on the cube (`Poly.upper`).
-/

namespace Nieuwland.HigherDimensions.Check

open Arith Charts

instance : Consts Poly where
  int n := Poly.const ⟨n, 0⟩
  dy n e := Poly.const ⟨n, e⟩

/-! ## Cells -/

/-- A cell of a chart: the bounds of its six variables. -/
structure Cell where
  lo : Array Dy
  hi : Array Dy

namespace Cell

def ofBox (b : Box) : Cell :=
  ⟨Array.ofFn fun i => Dy.ofDyadic (b.lo i), Array.ofFn fun i => Dy.ofDyadic (b.hi i)⟩

/-- The centre in variable `i`. -/
def mid (c : Cell) (i : Nat) : Dy := Dy.mulPow2 (c.lo.getD i 0 + c.hi.getD i 0) (-1)

/-- The half-width in variable `i`. -/
def half (c : Cell) (i : Nat) : Dy := Dy.mulPow2 (c.hi.getD i 0 - c.lo.getD i 0) (-1)

/-- The lower half in variable `i`. -/
def lower (c : Cell) (i : Nat) : Cell := { c with hi := c.hi.set! i (c.mid i) }

/-- The upper half in variable `i`. -/
def upper (c : Cell) (i : Nat) : Cell := { c with lo := c.lo.set! i (c.mid i) }

end Cell

/-! ## Polynomial helpers -/

/-- Whether `p` is a constant (one coefficient), and its value. -/
def constOf (p : Poly) : Option Dy :=
  if Layout.size p.degs == 1 then some ⟨p.get 0, p.exp⟩ else none

/-- `p` with every variable `i` with `sel i` replaced by `mid_i + half_i z_i`. -/
def shiftSel (sel : Nat → Bool) (cell : Cell) (p : Poly) : Poly :=
  Nat.fold 6 (fun i _ p => if sel i then p.shiftVar i (cell.mid i) (cell.half i) else p) p

/-- The least exponent of `z_i` in `p` (`deg + 1` if `p = 0`): a hint, checked by `lowZero`. -/
def lowExp (p : Poly) (i : Nat) : Nat :=
  let degs := Layout.pad p.degs (i + 1)
  let d := Layout.deg degs i
  let S := Layout.inner degs i
  Nat.fold (Layout.outer degs i) (fun a _ acc =>
    Nat.fold (min acc (d + 1)) (fun j _ acc' =>
      if acc' ≤ j then acc'
      else if Nat.any S (fun r _ => p.get ((a * (d + 1) + j) * S + r) != 0) then j
      else acc') acc) (d + 1)

/-- `p` divided by the largest power `z_i ^ k` that divides it exactly (`k ≤ deg`), and `k`. -/
def divVar (p : Poly) (i : Nat) : Poly × Nat :=
  let k := min (lowExp p i) (Layout.deg p.degs i)
  if 0 < k && p.lowZero i k then (p.dropBelow i k, k) else (p, 0)

/-- `p` divided by every power of a radius variable that divides it exactly, and the powers. -/
def divideOutK (rad : Array Bool) (p : Poly) : Poly × Array Nat :=
  Nat.fold 6 (fun i _ (acc : Poly × Array Nat) =>
    if rad.getD i false then
      let r := divVar acc.1 i
      (r.1, acc.2.push r.2)
    else (acc.1, acc.2.push 0)) (p, #[])

/-- `p` divided by every power of a radius variable that divides it exactly. -/
def divideOut (rad : Array Bool) (p : Poly) : Poly := (divideOutK rad p).1

/-! ## Bounds on a cell -/

/-- `p ≤ 0` on the cell (crude bound, else the radius variables shifted too and the cube bound). -/
def nonposOn (rad : Array Bool) (cell : Cell) (p : Poly) : Bool :=
  (p.crudeUpper rad cell.lo cell.hi).isNonpos ||
    (shiftSel (rad.getD · false) cell p).upper.isNonpos

/-- `p < 0` on the cell. -/
def negOn (rad : Array Bool) (cell : Cell) (p : Poly) : Bool :=
  (p.crudeUpper rad cell.lo cell.hi).isNeg || (shiftSel (rad.getD · false) cell p).upper.isNeg

/-! ## The maps -/

/-- The maps a leaf's checks read: the pose's numerator `N` (row-major) and denominator `D`, the
mirror normals and the correction monomials. -/
structure Maps where
  n : Array Poly
  d : Poly
  normals : Array (Array Poly)
  corr : Array Poly

def Maps.map (f : Poly → Poly) (M : Maps) : Maps :=
  ⟨M.n.map f, f M.d, M.normals.map (·.map f), M.corr.map f⟩

/-- The array of a function's values, read back as a function (computed once). -/
@[inline] def memo {n : Nat} (f : Fin n → Poly) : Fin n → Poly :=
  let a := Array.ofFn f
  fun i => a.getD i.val 0

/-- The variables `z₀, …, z₅` as polynomials. -/
def zVars : Fin 6 → Poly := fun i => Poly.var i.val

/-- **The global maps** of chart kind `k` (exact polynomials in `z₀, …, z₅`). -/
def globalMaps (D : ChartData) (T : NormalTables) (k : ChartKind) : Maps :=
  let m := memo (Formula.mOf D k zVars)
  let w := memo (Formula.wOf k zVars)
  let L := memo (Formula.phiLeft m w)
  let R := memo (Formula.phiRight m w)
  { n := Array.ofFn (n := 16) fun e =>
      Formula.phiNumOf L R ⟨e.val / 4, by omega⟩ ⟨e.val % 4, by omega⟩
    d := Formula.phiDen m w
    normals := ((Formula.normalsOf D T k zVars).map fun v => Array.ofFn v).toArray
    corr := (Formula.corrOf k zVars).toArray }

/-! ## Leaves -/

section Leaf

variable (B : BodyTables) (rad : Array Bool) (cell : Cell) (M : Maps)

/-- `(N q_v)_i = Σ_j N_ij q_vj`. -/
def nq (v i : Nat) : Poly :=
  Poly.lin ((List.range 4).map fun j =>
    (⟨B.qv v j, -(B.qExp : Int)⟩, M.n.getD (4 * i + j) 0)).toArray

/-- `ν ⬝ q_v` for a mirror normal `ν`. -/
def nuq (nu : Array Poly) (v : Nat) : Poly :=
  Poly.lin ((List.range 4).map fun j => (⟨B.qv v j, -(B.qExp : Int)⟩, nu.getD j 0)).toArray

/-- A witness's polynomials: the weights `μ_k` (triangle order), `E = Σ_k μ_k`, the segment ends
(`> 0`), and whether the weights must be checked `≥ 0`. -/
structure Weights where
  mu : Array Poly
  e : Poly
  ends : List Poly
  nonneg : Bool

/-- `[a, b, c][k]`. -/
def pick3 {α : Type} (t : α × α × α) : Nat → α
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

/-- The corrections' polynomials `Σ_j ζ_jk M_j` per vertex `k` of the triangle (the nonzero
`ζ_j` with their index `j`). -/
def corrW (nz : List ((Dy × Dy × Dy) × Nat)) (k : Nat) : Poly :=
  Poly.lin (nz.map fun (z, j) => (pick3 z k, M.corr.getD j 0)).toArray

/-- A fixed point's weights: `μ_k = λ_k (+ corrections)`, `E = 1`. -/
def fixedWeights (l : Dy × Dy × Dy) (nz : List ((Dy × Dy × Dy) × Nat)) : Weights :=
  let hasCorr := !nz.isEmpty
  let mu := Array.ofFn (n := 3) fun k =>
    if hasCorr then Poly.const (pick3 l k) + corrW M nz k else Poly.const (pick3 l k)
  ⟨mu, 1, [], hasCorr⟩

/-- A segment's weights from `l_a = ν ⬝ q_a` (apex), `l_b`, `l_c`: `μ_a = -sg (κ₁ l_b + κ₂ l_c)`,
`μ_b = sg κ₁ l_a`, `μ_c = sg κ₂ l_a` (`+ E` times the corrections), `E = κ₁ d₁ + κ₂ d₂` with the
ends `d₁ = sg (l_a - l_b)`, `d₂ = sg (l_a - l_c)`. -/
def segmentWeights (apex ib : Nat) (sg k₁ k₂ : Dy) (la lb lc : Poly)
    (nz : List ((Dy × Dy × Dy) × Nat)) : Weights :=
  let d₁ := Poly.scale sg (la - lb)
  let d₂ := Poly.scale sg (la - lc)
  let e := Poly.scale k₁ d₁ + Poly.scale k₂ d₂
  let base (k : Nat) : Poly :=
    if k = apex then Poly.scale (Dy.neg sg) (Poly.scale k₁ lb + Poly.scale k₂ lc)
    else if k = ib then Poly.scale (sg * k₁) la
    else Poly.scale (sg * k₂) la
  let hasCorr := !nz.isEmpty
  let mu := Array.ofFn (n := 3) fun k =>
    if hasCorr then base k + corrW M nz k * e else base k
  ⟨mu, e, [d₁, d₂], true⟩

/-- The other two vertex numbers of a triangle with apex `a`. -/
def others (a : Nat) : Nat × Nat :=
  match a with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | _ => (0, 1)

/-- A witness's nonzero corrections `ζ_j` with their index `j`. -/
def corrTerms (w : Witness) : List ((Dy × Dy × Dy) × Nat) :=
  ((w.zeta.map fun (a, b, c) => (Dy.ofDyadic a, Dy.ofDyadic b, Dy.ofDyadic c)).zipIdx.filter
    fun ((a, b, c), _) => a.man != 0 || b.man != 0 || c.man != 0).toList

/-- **A witness's weights** in the triangle `tri` (`none` if it is malformed). -/
def weights (tri : Nat × Nat × Nat) (w : Witness) : Option Weights :=
  let nz := corrTerms w
  if nz.all (fun ((a, b, c), _) => (a + b + c).man == 0) then
    match w.base with
    | .fixed l =>
      let l := (Dy.ofDyadic l.1, Dy.ofDyadic l.2.1, Dy.ofDyadic l.2.2)
      if 0 ≤ l.1.man && 0 ≤ l.2.1.man && 0 ≤ l.2.2.man && (l.1 + l.2.1 + l.2.2 - 1).man == 0 then
        some (fixedWeights M l nz)
      else none
    | .segment normal apex sign kappa =>
      let k₁ := Dy.ofDyadic kappa.1
      let k₂ := Dy.ofDyadic kappa.2
      if apex < 3 && (sign == 1 || sign == -1) && 0 ≤ k₁.man && 0 ≤ k₂.man &&
          (0 < k₁.man || 0 < k₂.man) then
        match M.normals[normal]? with
        | some nu =>
          some (segmentWeights M apex (others apex).1 ⟨sign, 0⟩ k₁ k₂ (nuq B nu (pick3 tri apex))
            (nuq B nu (pick3 tri (others apex).1)) (nuq B nu (pick3 tri (others apex).2)) nz)
        | none => none
      else none
  else none

/-- `μ * x` (a scaling if `μ` is a constant). -/
def mulW (mu x : Poly) : Poly :=
  match constOf mu with
  | some c => Poly.scale c x
  | none => mu * x

/-- `μ * x`, or `none` if `μ` is the constant `0`. -/
def mulW? (mu x : Poly) : Option Poly :=
  match constOf mu with
  | some c => if c.man == 0 then none else some (Poly.scale c x)
  | none => some (mu * x)

/-- `Σ pᵢ` (`0` for no terms). -/
def sumP : List Poly → Poly
  | [] => 0
  | p :: ps => ps.foldl (· + ·) p

/-- `X_i = Σ_k μ_k (N q_k)_i` over the triangle's vertices. -/
def xRow (tri : Nat × Nat × Nat) (W : Weights) (i : Nat) : Poly :=
  sumP ((List.range 3).filterMap fun k => mulW? (W.mu.getD k 0) (nq B M (pick3 tri k) i))

/-- `y = Σ_k c_k q_k` for constant weights `c` (`none` if a weight is not a constant). -/
def constY (tri : Nat × Nat × Nat) (W : Weights) : Option (Array Dy) :=
  match constOf (W.mu.getD 0 0), constOf (W.mu.getD 1 0), constOf (W.mu.getD 2 0) with
  | some c₀, some c₁, some c₂ =>
    let q (v j : Nat) : Dy := ⟨B.qv v j, -(B.qExp : Int)⟩
    some (Array.ofFn (n := 4) fun j => c₀ * q tri.1 j + c₁ * q tri.2.1 j + c₂ * q tri.2.2 j)
  | _, _, _ => none

/-- The link's `X_i`: `Σ_j y_j N_ij` for constant weights (one combination of four entries of
`N`), else `xRow`. -/
def xRows (tri : Nat × Nat × Nat) (W : Weights) : Array Poly :=
  match constY B tri W with
  | some yv => Array.ofFn (n := 4) fun i =>
    Poly.lin ((List.range 4).map fun j => (yv.getD j 0, M.n.getD (4 * i + j) 0)).toArray
  | none => Array.ofFn (n := 4) fun i => xRow B M tri W i

/-- The row `F_f = Σ_i p_i X_i - D E` of vertex `f` of `P`, with `mDE = -D E`. -/
def rowPoly (X : Array Poly) (mDE : Poly) (f : Nat) : Poly :=
  Poly.lin ((⟨1, 0⟩, mDE) :: (List.range 4).map fun i => (⟨B.pv f i, 0⟩, X.getD i 0)).toArray

/-- Vertex `f` of `P` as `s_i e_i + s_j e_j` with signs `s = ±1` (`true` for `-1`), if it is. -/
def pairOf (f : Nat) : Option ((Nat × Bool) × (Nat × Bool)) :=
  match (List.range 4).filter (B.pv f · != 0) with
  | [i, j] =>
    if (B.pv f i).natAbs == 1 && (B.pv f j).natAbs == 1 then
      some ((i, B.pv f i < 0), (j, B.pv f j < 0))
    else none
  | _ => none

/-- A polynomial divided by the radius powers that divide it, and the crude bound of the
quotient: `(powers, bound)`. -/
def divBound (q : Poly) : Array Nat × Dy :=
  let r := divideOutK rad q
  (r.2, r.1.crudeUpper rad cell.lo cell.hi)

/-- The half blocks `±X_i - D E / 2` (number `2 i` for `+`, `2 i + 1` for `-`), divided and
bounded. -/
def halfBlocks (X : Array Poly) (mDE : Poly) : Array (Array Nat × Dy) :=
  let h := Poly.scale ⟨1, -1⟩ mDE
  Array.ofFn (n := 8) fun b =>
    let x := X.getD (b.val / 2) 0
    divBound rad cell (if b.val % 2 == 0 then x + h else h - x)

/-- A pair row `F = A + B` from its half blocks' bounds: both `≤ 0`, or the same powers and the
sum `≤ 0`. -/
def pairOK (a b : Array Nat × Dy) : Bool :=
  (a.2.isNonpos && b.2.isNonpos) || (a.1 == b.1 && (a.2 + b.2).isNonpos)

/-- **The rows** `F_p = Σ_i p_i X_i - D E ≤ 0` for every vertex `p` of `P`: if every vertex is a
pair `±e_i ± e_j`, first from the half blocks, then (or else) each row divided and bounded. -/
def rowsOK (tri : Nat × Nat × Nat) (W : Weights) : Bool :=
  let X := xRows B M tri W
  let mDE := -(mulW W.e M.d)
  let rowOK (f : Nat) : Bool := nonposOn rad cell (divideOut rad (rowPoly B X mDE f))
  if (List.range B.p.size).all fun f => (pairOf B f).isSome then
    let hb := halfBlocks rad cell X mDE
    (List.range B.p.size).all fun f =>
      (match pairOf B f with
        | some ((i, si), (j, sj)) =>
          pairOK (hb.getD (2 * i + if si then 1 else 0) (#[], 0))
            (hb.getD (2 * j + if sj then 1 else 0) (#[], 0))
        | none => false) || rowOK f
  else (List.range B.p.size).all rowOK

/-- **A link** between the facets `f` and `g` with witness `w`. -/
def linkOK (f g : Nat) (w : Witness) : Bool :=
  match B.triangleOf f g with
  | none => false
  | some tri =>
    match weights B M tri w with
    | none => false
    | some W =>
      W.ends.all (fun d => negOn rad cell (-d)) &&
      (!W.nonneg || W.mu.all fun m => nonposOn rad cell (divideOut rad (-m))) &&
      rowsOK B rad cell M tri W

/-- **A loop leaf**: facets `F₀, …, F_K` with `F_K = -F₀`, one witness per link. -/
def loopOK (facets : Array Nat) (ws : Array Witness) : Bool :=
  0 < ws.size && facets.size == ws.size + 1 &&
  B.isAntipode (facets.getD 0 0) (facets.getD ws.size 0) &&
  (List.range ws.size).all fun l =>
    match ws[l]? with
    | some w => linkOK B rad cell M (facets.getD l 0) (facets.getD (l + 1) 0) w
    | none => false

/-- `tr (N g) - tr N = Σ_{i j} N_ij (g_ji - δ_ij)` for the table row `s` (`g = s / 2 ^ e`). -/
def traceSum (s : Array Int) (e : Nat) : Poly :=
  Poly.lin ((List.range 16).map fun x =>
    (⟨s.getD (4 * (x % 4) + x / 4) 0 - (if x / 4 = x % 4 then 2 ^ e else 0), -(e : Int)⟩,
      M.n.getD x 0)).toArray

/-- **A trace leaf**: `g` a proper symmetry of `P` and `tr (N g) - tr N > 0`. -/
def traceOK (g : Nat) : Bool :=
  B.symOk g && B.symDet g == 2 ^ (4 * B.symExp) &&
    negOn rad cell (-(divideOut rad (traceSum M (B.syms.getD g #[]) B.symExp)))

end Leaf

/-- The chamber weights `λ_j(m(z))` of a chart kind as polynomials. -/
def lamPolys (D : ChartData) (k : ChartKind) : Array Poly :=
  let m := memo (Formula.mOf D k zVars)
  Array.ofFn (n := 4) fun j => Formula.lamOf D m j

/-- **An outside leaf**: some chamber weight `λ_j(m) < 0` on the cell (`lam`: the chart kind's
`lamPolys`). -/
def outsideOK (lam : Array Poly) (cell : Cell) : Bool :=
  (List.finRange 4).any fun j => (shiftSel (fun _ => true) cell (lam.getD j 0)).upper.isNeg

/-- **A covered leaf**: the zone applies to the chart and its conditions are `≤ 0` on the cell. -/
def coveredOK (D : ChartData) (k : ChartKind) (lam : Array Poly) (cell : Cell) (zone : Zone) :
    Bool :=
  D.zoneApplies zone k &&
    (Formula.zoneOfL D (fun j => lam.getD j 0) zone k zVars).all fun p =>
      (shiftSel (fun _ => true) cell p).upper.isNonpos

/-- A leaf's proof on its cell. -/
def leafOK (B : BodyTables) (D : ChartData) (k : ChartKind) (lam : Array Poly) (rad : Array Bool)
    (cell : Cell) (M : Maps) : LeafProof Zone → Bool
  | .loop facets ws => loopOK B rad cell M facets ws
  | .trace g => traceOK B rad cell M g
  | .outside => outsideOK lam cell
  | .covered zone => coveredOK D k lam cell zone

/-- The tree's leaves on their cells, the maps halved along (not in the radius variables). -/
def walk (B : BodyTables) (D : ChartData) (k : ChartKind) (lam : Array Poly) (rad : Array Bool) :
    Tree Zone → Cell → Maps → Bool
  | .leaf pf, cell, M => leafOK B D k lam rad cell M pf
  | .split i lo hi, cell, M =>
    let r := rad.getD i false
    walk B D k lam rad lo (cell.lower i) (if r then M else M.map (·.halfShift i false)) &&
    walk B D k lam rad hi (cell.upper i) (if r then M else M.map (·.halfShift i true))

/-- The radius variables of a chart kind, as flags. -/
def radOf (k : ChartKind) : Array Bool := Array.ofFn fun i : Fin 6 => k.radius.contains i

/-- A chart kind's global data: its maps and its chamber weights (`lamPolys`). -/
structure KindData where
  maps : Maps
  lam : Array Poly

/-- The global data of a chart kind. -/
def kindData (D : ChartData) (T : NormalTables) (k : ChartKind) : KindData :=
  ⟨globalMaps D T k, lamPolys D k⟩

/-- **The check of a root** from its chart kind's global data `K` (`checkRoot`: computed here; a
certificate step may take it from `cachedKind`, built once per chart kind). -/
def checkRootK (B : BodyTables) (D : ChartData) (K : KindData) (k : ChartKind) (b : Box)
    (t : Tree Zone) : Bool :=
  let rad := radOf k
  let cell := Cell.ofBox b
  (List.range 6).all (fun i => !rad.getD i false || 0 ≤ (cell.lo.getD i 0).man) &&
    walk B D k K.lam rad t cell (K.maps.map (shiftSel (!rad.getD · false) cell))

/-- The check of a root from its chart kind's global maps `G`. -/
def checkRootWith (B : BodyTables) (D : ChartData) (G : Maps) (k : ChartKind) (b : Box)
    (t : Tree Zone) : Bool :=
  checkRootK B D ⟨G, lamPolys D k⟩ k b t

/-- **The check of a root**: chart kind `k`, box `b`, tree `t`. -/
def checkRoot (B : BodyTables) (D : ChartData) (T : NormalTables) (k : ChartKind) (b : Box)
    (t : Tree Zone) : Bool :=
  checkRootK B D (kindData D T k) k b t

/-- The global data of the chart kinds `ks`, each computed on first use (a closed constant of
this form is evaluated once per process by compiled code). -/
def kindCache (D : ChartData) (T : NormalTables) (ks : List ChartKind) :
    Array (ChartKind × Thunk KindData) :=
  (ks.map fun k => (k, Thunk.mk fun _ => kindData D T k)).toArray

/-- The global data of `k` from a cache (computed if `k` is not in it). -/
def cachedKind (D : ChartData) (T : NormalTables) (cache : Array (ChartKind × Thunk KindData))
    (k : ChartKind) : KindData :=
  match cache.find? fun e => decide (e.1 = k) with
  | some e => e.2.get
  | none => kindData D T k

/-- The global maps of the chart kinds `ks`, each computed on first use (a closed constant of
this form is evaluated once per process by compiled code). -/
def mapsCache (D : ChartData) (T : NormalTables) (ks : List ChartKind) :
    Array (ChartKind × Thunk Maps) :=
  (ks.map fun k => (k, Thunk.mk fun _ => globalMaps D T k)).toArray

/-- The global maps of `k` from a cache (computed if `k` is not in it). -/
def cachedMaps (D : ChartData) (T : NormalTables) (cache : Array (ChartKind × Thunk Maps))
    (k : ChartKind) : Maps :=
  match cache.find? fun e => decide (e.1 = k) with
  | some e => e.2.get
  | none => globalMaps D T k

end Nieuwland.HigherDimensions.Check
