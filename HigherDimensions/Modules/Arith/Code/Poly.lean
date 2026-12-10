import HigherDimensions.Modules.Arith.Code.Dyadic
import HigherDimensions.Modules.Arith.Code.Layout

/-!
# Exact dense dyadic polynomials (run-time code, core only)

`Poly` is a dense polynomial with integer coefficients over one power of two: the value at `z` is
`Σ_k coef[k] * 2 ^ exp * z^e(k)` in the layout `degs` (`Layout`). Every operation is total: a
missing coefficient reads as 0 and every result is well formed, so the lemmas
(`HigherDimensions/Modules/Arith/PolyLemmas.lean`) need no hypotheses about the inputs.

This is the exact engine of the checker (global chart maps, identity checks, the fallback of the
fast fixed-point path `Ball`). Shifts are one kernel, `fibreMap`: a matrix applied to the
coefficients of one variable in every fibre.
-/

namespace Nieuwland.HigherDimensions.Arith

open Layout

/-- The dense polynomial `Σ_k coef[k] * 2 ^ exp * z^e(k)` in the layout `degs`. -/
structure Poly where
  degs : Array Nat
  exp : Int
  coef : Array Int
  deriving Inhabited, Repr, DecidableEq

namespace Poly

/-- The coefficient (mantissa) of index `k`, 0 if missing. -/
@[inline] def get (p : Poly) (k : Nat) : Int := p.coef.getD k 0

/-- The constant `c`. -/
def const (c : Dy) : Poly := ⟨#[], c.exp, #[c.man]⟩

instance {n : Nat} : OfNat Poly n := ⟨const ⟨n, 0⟩⟩

/-- `c * z^e`. -/
def mono (e : Array Nat) (c : Dy) : Poly :=
  ⟨e, c.exp, (Array.replicate (size e - 1) 0).push c.man⟩

/-- The variable `z i`. -/
def var (i : Nat) : Poly := mono ((Array.replicate i 0).push 1) ⟨1, 0⟩

/-! Integer helpers of the hot loops: `Int.shiftLeft` is not native in core (several bignum
operations, even for a shift by `0`), and a product or a sum with `0` still allocates when the
other operand is big. -/

/-- `2 ^ s` (one natural shift). -/
@[inline] def pow2 (s : Nat) : Int := ((1 <<< s : Nat) : Int)

/-- `m * x`, skipping `x = 0`. -/
@[inline] def mulZ (m x : Int) : Int := if x = 0 then 0 else m * x

/-- `a + b`, skipping a zero summand. -/
@[inline] def addZ (a b : Int) : Int := if b = 0 then a else if a = 0 then b else a + b

/-- `x * 2 ^ s` given `m = 2 ^ s` (no product for `s = 0`). -/
@[inline] def shl (x : Int) (s : Nat) (m : Int) : Int := if s = 0 then x else mulZ m x

/-- `acc + w * x`, skipping zero factors. -/
@[inline] def addMul (acc w x : Int) : Int :=
  if x = 0 then acc else if w = 0 then acc else addZ acc (w * x)

/-- The same values at exponent `e` (exact if `e ≤ p.exp`). -/
def rescale (p : Poly) (e : Int) : Poly :=
  let s := (p.exp - e).toNat
  let m := pow2 s
  ⟨p.degs, e, p.coef.map fun (x : Int) => shl x s m⟩

/-- Adds `val k` at index `idx k` of `out`, for `k < n` (a scatter; zero values are skipped). -/
@[inline] def scatter (out : Array Int) (n : Nat) (idx : Nat → Nat) (val : Nat → Int) : Array Int :=
  Nat.fold n (fun k _ acc =>
    let v := val k
    if v = 0 then acc else acc.modify (idx k) (addZ · v)) out

/-- The same polynomial in the layout `degs` (at least `p.degs` in every variable), padded with
zeros to `p.degs`'s length if shorter. -/
def widen (p : Poly) (degs : Array Nat) : Poly :=
  let n := max p.degs.size degs.size
  let fl := pad p.degs n
  let tl := pad degs n
  let rp := remap fl tl
  ⟨tl, p.exp, scatter (Array.replicate (size tl) 0) (size fl) (fun k => rp[k]!) p.get⟩

/-- The sum of two polynomials in the same layout, at exponent `e ≤` both exponents. -/
def addSame (p q : Poly) (e : Int) : Poly :=
  let sp := (p.exp - e).toNat
  let sq := (q.exp - e).toNat
  let mp := pow2 sp
  let mq := pow2 sq
  ⟨p.degs, e, Array.ofFn (n := size p.degs) fun k =>
    addZ (shl (p.get k) sp mp) (shl (q.get k) sq mq)⟩

def add (p q : Poly) : Poly :=
  let e := min p.exp q.exp
  if p.degs == q.degs then addSame p q e
  else
    let j := join p.degs q.degs
    addSame (p.widen j) (q.widen j) e

def neg (p : Poly) : Poly := ⟨p.degs, p.exp, p.coef.map (- ·)⟩

def sub (p q : Poly) : Poly := add p (neg q)

/-- `c * p`. -/
def scale (c : Dy) (p : Poly) : Poly := ⟨p.degs, p.exp + c.exp, p.coef.map (mulZ c.man ·)⟩

/-- `p + c * q`. -/
def axpy (p : Poly) (c : Dy) (q : Poly) : Poly := add p (scale c q)

def mul (p q : Poly) : Poly :=
  let n := max p.degs.size q.degs.size
  let dp := pad p.degs n
  let dq := pad q.degs n
  let dr := Layout.add dp dq
  let rp := remap dp dr
  let rq := remap dq dr
  let nq := size dq
  let out := Nat.fold (size dp) (fun k₁ _ acc =>
      let a := p.get k₁
      if a == 0 then acc else
      Nat.fold nq (fun k₂ _ acc =>
        let b := q.get k₂
        if b == 0 then acc else acc.modify (rp[k₁]! + rq[k₂]!) (· + a * b)) acc)
    (Array.replicate (size dr) 0)
  ⟨dr, p.exp + q.exp, out⟩

/-- `c * z^e * p`. -/
def mulMono (p : Poly) (e : Array Nat) (c : Dy) : Poly := mul p (mono e c)

instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨sub⟩
instance : Neg Poly := ⟨neg⟩
instance : Mul Poly := ⟨mul⟩

/-- The matrix `W` (rows `k ≤ d'`, columns `j ≤ deg i`, times `2 ^ wexp`) applied in variable `i`:
`z_i ^ j` becomes `Σ_k W[k][j] 2^wexp z_i ^ k` in every fibre. -/
def fibreMap (p : Poly) (i d' : Nat) (W : Array (Array Int)) (wexp : Int) : Poly :=
  let degs := pad p.degs (i + 1)
  let d := deg degs i
  let S := inner degs i
  ⟨degs.set! i d', p.exp + wexp,
    build3 (outer degs i) (d' + 1) S fun a k r =>
      let row := W.getD k #[]
      Nat.fold (d + 1)
        (fun j _ acc => addMul acc (row.getD j 0) (p.get ((a * (d + 1) + j) * S + r))) 0⟩

/-- `binom n k` by the product formula (equal to `Nat.choose`). -/
def binom (n k : Nat) : Nat :=
  Nat.fold k (fun i _ acc => acc * (n - i) / (i + 1)) 1

/-- The Taylor matrix of `x ↦ c + h x` up to degree `d`, entries `C(j,k) c^(j-k) h^k` (row `k`,
column `j`), as integers times `2 ^ E` with `E = d * min (min c.exp h.exp) 0`. -/
def taylor (c h : Dy) (d : Nat) : Array (Array Int) × Int :=
  let E : Int := d * min (min c.exp h.exp) 0
  (Array.ofFn (n := d + 1) fun k => Array.ofFn (n := d + 1) fun j =>
    if k.1 ≤ j.1 then
      ((binom j k : Int) * c.man ^ (j.1 - k.1) * h.man ^ k.1)
        <<< (c.exp * (j.1 - k.1 : Nat) + h.exp * (k.1 : Nat) - E).toNat
    else 0, E)

/-- `p` with `z_i` replaced by `c + h z_i`. -/
def shiftVar (p : Poly) (i : Nat) (c h : Dy) : Poly :=
  let d := deg p.degs i
  let t := taylor c h d
  fibreMap p i d t.1 t.2

/-- `p` with `z_i` replaced by `(± 1 + z_i) / 2` (the lower half for `up = false`). -/
def halfShift (p : Poly) (i : Nat) (up : Bool) : Poly :=
  shiftVar p i ⟨if up then 1 else -1, -1⟩ ⟨1, -1⟩

/-- `p` shifted in every variable `i < cs.size`. -/
def shiftAll (p : Poly) (cs hs : Array Dy) : Poly :=
  Nat.fold cs.size (fun i h acc => shiftVar acc i cs[i] (hs.getD i ⟨1, 0⟩)) p

/-- Whether every coefficient of exponent `< k` in variable `i` is zero. -/
def lowZero (p : Poly) (i k : Nat) : Bool :=
  let degs := pad p.degs (i + 1)
  let d := deg degs i
  let S := inner degs i
  Nat.all (outer degs i) fun a _ => Nat.all (min k (d + 1)) fun j _ => Nat.all S fun r _ =>
    p.get ((a * (d + 1) + j) * S + r) == 0

/-- The quotient by `z_i ^ k` of the terms of exponent `≥ k` in variable `i` (the terms below are
dropped: exact division when `lowZero p i k`). -/
def dropBelow (p : Poly) (i k : Nat) : Poly :=
  let d := deg p.degs i
  fibreMap p i (d - k) (Array.ofFn (n := d - k + 1) fun k' => Array.ofFn (n := d + 1) fun j =>
    if j.1 = k'.1 + k then 1 else 0) 0

/-- The terms of exponent `< k` in variable `i`. -/
def truncBelow (p : Poly) (i k : Nat) : Poly :=
  let d := deg p.degs i
  fibreMap p i d (Array.ofFn (n := d + 1) fun k' => Array.ofFn (n := d + 1) fun j =>
    if j.1 = k'.1 ∧ j.1 < k then 1 else 0) 0

/-- `truncBelow (mul p q) i k`, by multiplying the truncated factors. -/
def mulTrunc (p q : Poly) (i k : Nat) : Poly :=
  truncBelow (mul (truncBelow p i k) (truncBelow q i k)) i k

/-- Whether every coefficient is zero. -/
def isZero (p : Poly) : Bool := Nat.all (size p.degs) fun k _ => p.get k == 0

/-- Rust's cube-bound sum over the block at `off` with layout `ds`: `|c|` where some exponent is odd
(`odd`), `max c 0` where all are even. -/
def boundSum (p : Poly) : List Nat → Nat → Bool → Int
  | [], off, odd => let c := p.get off; if odd then (c.natAbs : Int) else max c 0
  | d :: ds, off, odd => Nat.fold (d + 1) (fun j _ acc =>
      acc + boundSum p ds (off + j * sizeL ds) (odd || j % 2 == 1)) 0

/-- Rust's upper bound on the cube `[-1, 1]^n` (`bound_on_cube`): `c₀ + Σ_{a ≠ 0} (|c_a|` if some
exponent of `a` is odd, else `max c_a 0)`. -/
def upper (p : Poly) : Dy := ⟨boundSum p p.degs.toList 0 false + min (p.get 0) 0, p.exp⟩

/-- A lower bound on the cube (`-upper (-p)`). -/
def lower (p : Poly) : Dy := Dy.neg (upper (neg p))

/-- The upper bounds of `slots[0] + Σ_i row[i] * slots[i+1]`, one per row. -/
def upperRows (slots : Array Poly) (rows : Array (Array Dy)) : Array Dy :=
  rows.map fun row =>
    upper (Nat.fold row.size (fun i h acc => axpy acc row[i] (slots.getD (i + 1) (const 0)))
      (slots.getD 0 (const 0)))

/-! ### Bounds on a box with radius variables -/

/-- `x ^ j`, read from the table `t` of powers of `x` when it has the entry. -/
@[inline] def powAt (t : Array Dy) (x : Dy) (j : Nat) : Dy :=
  if h : j < t.size then t[j] else x.pow j

/-- The powers `x ^ 0, ..., x ^ d`. -/
def powTable (x : Dy) (d : Nat) : Array Dy := Array.ofFn (n := d + 1) fun j => x.pow j

/-- The crude bound of one term `c * m`, where the monomial `m` is a product of radius powers in
`[zlo, zhi]` (`0 ≤ zlo`) and of cube powers that are odd (`odd`), even and not all constant
(`even`), or all constant. -/
def crudeTerm (c : Int) (zlo zhi : Dy) (odd even : Bool) : Dy :=
  if c = 0 then 0
  else if odd then Dy.mul ⟨c.natAbs, 0⟩ zhi
  else if c < 0 then (if even then 0 else Dy.mul ⟨c, 0⟩ zlo)
  else Dy.mul ⟨c, 0⟩ zhi

/-- The sum of `crudeTerm` over the coefficients of the layout `ds` from the variable `i` on, at
offset `off`: radius variables (`rad`) multiply `zlo`, `zhi` by powers of `lo`, `hi` (tables
`plo`, `phi`), cube variables update `odd`, `even`. -/
def crudeSum (p : Poly) (rad : Array Bool) (lo hi : Array Dy) (plo phi : Array (Array Dy)) :
    Nat → List Nat → Nat → Dy → Dy → Bool → Bool → Dy
  | _, [], off, zlo, zhi, odd, even => crudeTerm (p.get off) zlo zhi odd even
  | i, d :: ds, off, zlo, zhi, odd, even => Nat.fold (d + 1) (fun j _ acc =>
      acc + if rad.getD i false then
        crudeSum p rad lo hi plo phi (i + 1) ds (off + j * sizeL ds)
          (zlo * powAt (plo.getD i #[]) (lo.getD i 0) j)
          (zhi * powAt (phi.getD i #[]) (hi.getD i 0) j) odd even
      else crudeSum p rad lo hi plo phi (i + 1) ds (off + j * sizeL ds) zlo zhi
        (odd || j % 2 == 1) (even || 0 < j)) 0

/-- The crude bound term by term (a dyadic product per coefficient; `crudeUpper` computes the same
value faster). -/
def crudeRef (p : Poly) (rad : Array Bool) (lo hi : Array Dy) : Dy :=
  let n := p.degs.size
  let plo := Array.ofFn (n := n) fun i => powTable (lo.getD i 0) (deg p.degs i)
  let phi := Array.ofFn (n := n) fun i => powTable (hi.getD i 0) (deg p.degs i)
  Dy.mulPow2 (crudeSum p rad lo hi plo phi 0 p.degs.toList 0 1 1 false false) p.exp

/-- The radius layout from the variable `i` on: the degree of each radius variable (`rad`), `0` for
the others. -/
def radL (rad : Array Bool) : Nat → List Nat → List Nat
  | _, [] => []
  | i, d :: ds => (if rad.getD i false then d else 0) :: radL rad (i + 1) ds

/-- The crude bound's integer sums by radius monomial, from the variable `i` on (layout `ds`, offset
`off`; `rs` is the radius layout `radL rad i ds`, `roff` the offset in it): each coefficient goes to
the entry `roff` of `acc` (bounded with the upper ends of the radius variables) or `R + roff`
(the negative coefficients of monomials constant in the cube variables, bounded with the lower
ends), with the sign rules of `crudeTerm`. -/
def crudeAcc (p : Poly) (rad : Array Bool) (R : Nat) :
    Nat → List Nat → List Nat → Nat → Nat → Bool → Bool → Array Int → Array Int
  | _, [], _, off, roff, odd, even, acc =>
    let c := p.get off
    if c = 0 then acc
    else if odd then acc.modify roff (· + (c.natAbs : Int))
    else if c < 0 then (if even then acc else acc.modify (R + roff) (· + c))
    else acc.modify roff (· + c)
  | i, d :: ds, rs, off, roff, odd, even, acc =>
    let S := sizeL ds
    let rs' := rs.tail
    let RS := sizeL rs'
    if rad.getD i false then
      Nat.fold (d + 1) (fun j _ acc =>
        crudeAcc p rad R (i + 1) ds rs' (off + j * S) (roff + j * RS) odd even acc) acc
    else
      Nat.fold (d + 1) (fun j _ acc =>
        crudeAcc p rad R (i + 1) ds rs' (off + j * S) roff (odd || j % 2 == 1) (even || 0 < j)
          acc) acc

/-- An upper bound of `p` on the box where the variables `i` with `rad[i]` lie in
`[lo[i], hi[i]]` (`0 ≤ lo[i]`) and the others in `[-1, 1]` (the checker's crude bound; it is
`upper p` when no variable is a radius). The value of `crudeRef`, computed with one integer
addition per coefficient (`crudeAcc`), then `crudeRef` of the two small polynomials of those sums in
the radius variables. -/
def crudeUpper (p : Poly) (rad : Array Bool) (lo hi : Array Dy) : Dy :=
  let rl := radL rad 0 p.degs.toList
  let R := sizeL rl
  let acc := crudeAcc p rad R 0 p.degs.toList rl 0 0 false false (Array.replicate (2 * R) 0)
  crudeRef ⟨⟨rl⟩, p.exp, acc.extract 0 R⟩ rad lo hi +
    crudeRef ⟨⟨rl⟩, p.exp, acc.extract R (2 * R)⟩ rad lo hi

example : crudeUpper (mk #[2] 0 #[1, -2, 1]) #[false] #[] #[] = ⟨4, 0⟩ := by decide +kernel
/-- `(1 - z)^2` on `z ∈ [1/2, 1]`: `1 - 2 * (1/2) + 1 = 1` (the true maximum is `1/4`). -/
example : crudeUpper (mk #[2] 0 #[1, -2, 1]) #[true] #[⟨1, -1⟩] #[⟨1, 0⟩] = ⟨2, -1⟩ := by
  decide +kernel

/-! ### Linear combinations in one pass -/

/-- The layout of `lin`: the per-variable maximum of the terms' layouts. -/
def linDegs (ts : Array (Dy × Poly)) : Array Nat :=
  Nat.fold ts.size (fun t h acc => join acc ts[t].2.degs) #[]

/-- The exponent of `lin`: the least `c.exp + p.exp` over the terms `(c, p)` with `c ≠ 0` (0 if
there is none). -/
def linExp (ts : Array (Dy × Poly)) : Int :=
  (Nat.fold ts.size (fun t _ (acc : Option Int) =>
    if ts[t].1.man = 0 then acc else
    some (min (acc.getD (ts[t].1.exp + ts[t].2.exp)) (ts[t].1.exp + ts[t].2.exp))) none).getD 0

/-- One term `c * p` added into the coefficients `out` of the layout `degs` at the exponent `e`. -/
@[inline] def linAdd (degs : Array Nat) (e : Int) (out : Array Int) (c : Dy) (p : Poly) :
    Array Int :=
  if c.man = 0 then out else
  let m := c.man * pow2 (c.exp + p.exp - e).toNat
  if p.degs == degs then scatter out (size degs) (fun k => k) fun k => mulZ m (p.get k)
  else
    let fl := pad p.degs degs.size
    let rp := remap fl degs
    scatter out (size fl) (fun k => rp[k]!) fun k => mulZ m (p.get k)

/-- `Σ_t c_t * p_t` for the terms `(c_t, p_t)` of `ts`, in one pass (terms with `c_t = 0` are
skipped; no terms give 0). -/
def lin (ts : Array (Dy × Poly)) : Poly :=
  let degs := linDegs ts
  let e := linExp ts
  ⟨degs, e, Nat.fold ts.size (fun t h out => linAdd degs e out ts[t].1 ts[t].2)
    (Array.replicate (size degs) 0)⟩

/-- `3 x - (1/2) y` from `x`, `y`, and a zero term: layout `[1, 1]`, exponent `-1`. -/
example : lin #[(⟨3, 0⟩, var 0), (⟨-1, -1⟩, var 1), (⟨0, 5⟩, var 0)] =
    ⟨#[1, 1], -1, #[0, -1, 6, 0]⟩ := by decide +kernel

/-! Examples (kernel-checked; `decide +kernel` where the elaborator's reduction gives up). Two
variables `z₀, z₁`; in the layout `[d₀, d₁]` the coefficient of `z₀^a z₁^b` sits at
`a * (d₁ + 1) + b`. -/

/-- `(z₀ + z₁)(z₀ - z₁) = z₀² - z₁²` in the layout `[2, 2]`: `-1` at `z₁²` (index 2), `1` at `z₀²`
(index 6). -/
example : ((var 0 + var 1) * (var 0 - var 1)).degs = #[2, 2] ∧
    ((var 0 + var 1) * (var 0 - var 1)).coef = #[0, 0, -1, 0, 0, 0, 1, 0, 0] := by decide +kernel

/-- The upper child in `z₀`: `z₀² ↦ ((1 + z₀) / 2)² = (1 + 2 z₀ + z₀²) / 4`. -/
example : (mk #[2] 0 #[0, 0, 1]).halfShift 0 true = ⟨#[2], -2, #[1, 2, 1]⟩ := by decide

/-- The lower child in `z₁` of `z₀ z₁`: `z₀ (-1 + z₁) / 2`. -/
example : ((mk #[1, 1] 0 #[0, 0, 0, 1]).halfShift 1 false).coef = #[0, 0, -1, 1] := by decide

/-- `z₀² - 1` at `z₀ ↦ 1/2 + z₀/2`: `(-3 + 2 z₀ + z₀²) / 4`. -/
example : ((var 0 * var 0 - 1).shiftVar 0 ⟨1, -1⟩ ⟨1, -1⟩).coef = #[-3, 2, 1] := by
  decide +kernel

/-- `z₁ + z₀ z₁ = z₁ (1 + z₀)`: the low part in `z₁` vanishes, and the quotient is `1 + z₀`. -/
example : (mk #[1, 1] 0 #[0, 1, 0, 1]).lowZero 1 1 = true ∧
    (mk #[1, 1] 0 #[0, 1, 0, 1]).dropBelow 1 1 = ⟨#[1, 0], 0, #[1, 1]⟩ := by decide

/-- Rust's cube bound of `1 - 2 z₀ + z₀²`: `1 + |-2| + max 1 0 = 4` (the maximum, at `z₀ = -1`);
the lower bound is `-1` (the minimum is 0). -/
example : (mk #[2] 0 #[1, -2, 1]).upper = ⟨4, 0⟩ ∧ (mk #[2] 0 #[1, -2, 1]).lower = ⟨-1, 0⟩ := by
  decide +kernel

end Poly

end Nieuwland.HigherDimensions.Arith
