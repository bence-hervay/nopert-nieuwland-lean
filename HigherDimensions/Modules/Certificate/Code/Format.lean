import HigherDimensions.Modules.Certificate.Code.Chunk
import HigherDimensions.Modules.Check.Code.Cert
import HigherDimensions.Modules.Charts.Code.Kinds

/-!
# The certificate format `CRT1`: root records

A chunk of format `CRT1` (`Modules/Certificate/Code/Chunk.lean` for the header and the framing)
holds one record per root: its chart kind and box (for comparison with the atlas) and its tree of
halvings with the leaves' proofs, in the types of `Modules/Check/Code/Cert.lean`. The writer is the
Rust exporter `code/nopert4/examples/lean_export.rs`, whose header documents the same layout:

- chart kind: `gamma` tag (0 polar (face), 1 edge (edge, face, patch: `gamma` 0 near, 1 far), 2 ray
  (ray, edge, face, patch: `gamma` 0 near, 1 far, 2 cornerNear, 3 cornerMid, 4 spot (dir, sigma),
  5 cusp (dir, corner))), every field `gamma`;
- box: `gamma` variable count (6), then per variable the `dyadic`s `lo` and `hi` (`int6` m, `int6`
  e, the value `m 2^e`);
- tree in preorder: a split is bit 0, `bits 3` variable, the lower then the upper half's tree; a
  leaf is bit 1 and `bits 2` kind:
  - 0 loop: `gamma` (links - 1), `bits 5` per facet (links + 1 facets), per link a witness: bit 0
    fixed (`nat6` λ₀, λ₁ scaled; λ₂ = 1 - λ₀ - λ₁) or bit 1 segment (`gamma` normal, `gamma` apex,
    sign bit (1 for +1), `nat6` κ₀, κ₁ scaled), then its corrections (`gamma` count, per correction
    `int6` ζ₀, ζ₁ scaled, ζ₂ = -ζ₀ - ζ₁);
  - 1 trace: `bits 11` the symmetry; 2 outside;
  - 3 covered: `gamma` zone tag (0 edge (edge), 1 ray (ray), 2 spot (sigma), 3 corner, 4 cusp
    (corner)), fields `gamma`.

Scaled numbers are integers `n` meaning `n 2^-30`. Nothing decoded is trusted (the checker checks
the sums and signs); a malformed record makes the chunk fail. Core Lean only.
-/

namespace Nieuwland.HigherDimensions.Certificate

open Check Charts

/-- The magic bytes of the format (`CRT1`). -/
def magicCRT1 : List UInt8 := [67, 82, 84, 49]

/-- The scale of witness numbers: `n ↦ n 2^-30`. -/
def scaled (n : Int) : Dyadic := .ofIntWithPrec n 30

/-- A `gamma`-coded number below `n`. -/
def getFin (n : Nat) : Dec (Fin n) := do
  let v ← gamma
  if h : v < n then pure ⟨v, h⟩ else throw s!"{v} is not below {n}"

/-- `n` items. -/
def getArray {α : Type} (f : Dec α) : Nat → Array α → Dec (Array α)
  | 0, acc => pure acc
  | n + 1, acc => do
    let x ← f
    getArray f n (acc.push x)

def getPatch : Dec Patch := do
  match ← gamma with
  | 0 => pure .near
  | 1 => pure .far
  | 2 => pure .cornerNear
  | 3 => pure .cornerMid
  | 4 => do
    let dir ← getFin 8
    let sigma ← gamma
    pure (.spot dir sigma)
  | 5 => do
    let dir ← getFin 4
    let corner ← getFin 4
    pure (.cusp dir corner)
  | t => throw s!"patch tag {t}"

def getEdgePatch : Dec EdgePatch := do
  match ← gamma with
  | 0 => pure .near
  | 1 => pure .far
  | t => throw s!"edge patch tag {t}"

def getKind : Dec ChartKind := do
  match ← gamma with
  | 0 => return .polar (← getFin 6)
  | 1 => do
    let e ← getFin 6
    let f ← getFin 6
    return .edge e f (← getEdgePatch)
  | 2 => do
    let r ← getFin 4
    let e ← getFin 6
    let f ← getFin 6
    return .ray r e f (← getPatch)
  | t => throw s!"chart tag {t}"

/-- A dyadic `m 2^e`. -/
def getDyadic : Dec Dyadic := do
  let m ← int6
  let e ← int6
  pure (.ofIntWithPrec m (-e))

def getBox : Dec Box := do
  let n ← gamma
  unless n = 6 do throw s!"a box of {n} variables"
  let v ← getArray (do let lo ← getDyadic; let hi ← getDyadic; pure (lo, hi)) 6 #[]
  pure { lo := fun i => (v[i]?.map (·.1)).getD 0, hi := fun i => (v[i]?.map (·.2)).getD 0 }

def getZeta : Dec (Array (Dyadic × Dyadic × Dyadic)) := do
  let n ← gamma
  getArray (do
    let a ← int6
    let b ← int6
    pure (scaled a, scaled b, scaled (-a - b))) n #[]

def getWitness : Dec Witness := do
  let base ← do
    if ← bit then
      let normal ← gamma
      let apex ← gamma
      let sign : Int := if ← bit then 1 else -1
      let k₀ ← nat6
      let k₁ ← nat6
      pure (WitnessBase.segment normal apex sign (scaled k₀, scaled k₁))
    else
      let l₀ ← nat6
      let l₁ ← nat6
      pure (WitnessBase.fixed (scaled l₀, scaled l₁, scaled (2 ^ 30 - l₀ - l₁)))
  return { base, zeta := ← getZeta }

def getZone : Dec Zone := do
  match ← gamma with
  | 0 => return .edge (← getFin 6)
  | 1 => return .ray (← getFin 4)
  | 2 => return .spot (← gamma)
  | 3 => pure .corner
  | 4 => return .cusp (← getFin 4)
  | t => throw s!"zone tag {t}"

def getProof : Dec (LeafProof Zone) := do
  match ← bits 2 with
  | 0 => do
    let k := (← gamma) + 1
    let facets ← getArray (bits 5) (k + 1) #[]
    let ws ← getArray getWitness k #[]
    pure (.loop facets ws)
  | 1 => return .trace (← bits 11)
  | 2 => pure .outside
  | _ => return .covered (← getZone)

/-- A tree in preorder (at most `fuel` nodes deep). -/
def getTree : Nat → Dec (Tree Zone)
  | 0 => throw "a tree deeper than the data"
  | fuel + 1 => do
    if ← bit then
      return .leaf (← getProof)
    else
      let v ← bits 3
      if h : v < 6 then
        let lo ← getTree fuel
        let hi ← getTree fuel
        pure (.split ⟨v, h⟩ lo hi)
      else throw s!"a split of variable {v}"

/-- One root's record. -/
structure Record where
  kind : ChartKind
  box : Box
  tree : Tree Zone

/-- A root's record (its tree at most as deep as the data has bits). -/
def getRecord : Dec Record := fun r => (do
  let kind ← getKind
  let box ← getBox
  let tree ← getTree (7 * r.data.size)
  pure (Record.mk kind box tree)) r

/-- Equal boxes (as dyadic bounds). -/
def boxBEq (a b : Box) : Bool :=
  (List.finRange 6).all fun i => a.lo i == b.lo i && a.hi i == b.hi i

/-- The step of a `CRT1` chunk for root `j`: read its record, take its chart kind and box from the
atlas (`none`: no such root), compare them with the record's, and run `check` on the tree. -/
def recordStep (atlas : Nat → Option (ChartKind × Box)) (check : ChartKind → Box → Tree Zone → Bool)
    (j : Nat) : Dec Bool := fun r =>
  match getRecord r with
  | .ok rc r' =>
    match atlas j with
    | some (k, b) => .ok (rc.kind == k && boxBEq rc.box b && check k b rc.tree) r'
    | none => .ok false r'
  | .error e s => .error e s

/-- If `check` accepts a tree only where `Q k b` holds, a `CRT1` chunk's steps prove `Q` for the
atlas's root `j` (its kind and box), whatever the records hold. -/
theorem recordStep_sound {atlas : Nat → Option (ChartKind × Box)}
    {check : ChartKind → Box → Tree Zone → Bool} {Q : ChartKind → Box → Prop}
    (hc : ∀ k b t, check k b t = true → Q k b) :
    StepSound (fun j => ∀ k b, atlas j = some (k, b) → Q k b) (recordStep atlas check) := by
  intro j r r' h k b hj
  simp only [recordStep] at h
  split at h
  · rw [hj] at h
    simp only [EStateM.Result.ok.injEq, Bool.and_eq_true] at h
    exact hc _ _ _ h.1.2
  · cases h

end Nieuwland.HigherDimensions.Certificate
