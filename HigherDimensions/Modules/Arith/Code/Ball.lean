import HigherDimensions.Modules.Arith.Code.Poly

/-!
# Fixed-point polynomial balls (run-time code, core only)

A `Ball` is a dense polynomial with 64-bit integer coefficients `mid` over one power of two
`2 ^ exp` (one exponent per polynomial), with a bound `norm` on the l1 norm of `mid` and an error
radius `err`, both in units of `2 ^ exp`. It stands for every real coefficient vector within
`err * 2 ^ exp` of `mid * 2 ^ exp` in the l1 norm. On the cube `[-1, 1]^n` every monomial has
absolute value at most 1, so the values differ by at most `err * 2 ^ exp` there.

Each operation checks, from the norms alone, that its 64-bit arithmetic cannot overflow, and
returns `none` otherwise (the caller then falls back to the exact `Poly`). Results are kept at
`norm < 2 ^ normBits`; operations whose results grow shift right (`coarsen`), adding rounding error.
Products, substitutions and linear combinations first reduce their operands (to `norm < 2 ^ 31` for
balanced products), so that a product of two words fits in 62 bits.

Words: an `Int64` coefficient `x` is stored in an `Array Nat` as `(x + 2 ^ 62) mod 2 ^ 64`, which
the runtime keeps unboxed when `|x| < 2 ^ 62` (an `Array Int64` would box every element); `Word.dec`
and `Word.enc` convert, and `Word.dec (Word.enc x) = x` for every `x`.
-/

namespace Nieuwland.HigherDimensions.Arith

namespace Word

/-- `2 ^ 62`, the bias of stored words. -/
def bias : UInt64 := 4611686018427387904

/-- The stored word of 0. -/
def zero : Nat := 4611686018427387904

/-- The value of a stored word. -/
@[inline] def dec (n : Nat) : Int64 := (n.toUInt64 - bias).toInt64

/-- The stored word of a value. -/
@[inline] def enc (x : Int64) : Nat := (x.toUInt64 + bias).toNat

end Word

/-- Every ball's norm is below `2 ^ normBits`. -/
def normBits : Nat := 50

/-- A fixed-point polynomial ball: coefficients `mid` (words) at `2 ^ exp`, l1 norm at most `norm`,
l1 error radius `err` (both in units of `2 ^ exp`). -/
structure Ball where
  degs : Array Nat
  exp : Int
  mid : Array Nat
  norm : Nat
  err : Nat
  deriving Inhabited, Repr

namespace Ball

open Layout

/-- The coefficient of index `k` (0 if missing). -/
@[inline] def get (b : Ball) (k : Nat) : Int64 := Word.dec (b.mid.getD k Word.zero)

/-- The l1 norm of integer coefficients. -/
def l1 (cs : Array Int) : Nat := cs.foldl (fun acc c => acc + c.natAbs) 0

/-- `floor (x / 2 ^ t)` for `t ≥ 0`, `x * 2 ^ (-t)` for `t < 0`. -/
@[inline] def shiftInt (x : Int) (t : Int) : Int :=
  if 0 ≤ t then x >>> t.toNat else x <<< (-t).toNat

/-- `⌈x * 2 ^ t⌉` for a natural number `x`. -/
@[inline] def ceilShift (x : Nat) (t : Int) : Nat :=
  if 0 ≤ t then x * 2 ^ t.toNat else (x + 2 ^ (-t).toNat - 1) / 2 ^ (-t).toNat

/-- The ball of `p`'s coefficients rounded down to the exponent `e` (exact if `e ≤ p.exp`), if
their norm is below `2 ^ normBits`. -/
def ofPolyAt (p : Poly) (e : Int) : Option Ball :=
  let cs := Array.ofFn (n := size p.degs) fun k => shiftInt (p.get k) (e - p.exp)
  let n := l1 cs
  if n < 2 ^ normBits then
    some ⟨p.degs, e, cs.map fun c => Word.enc c.toInt64, n, if e ≤ p.exp then 0 else size p.degs⟩
  else none

/-- The ball of `p`: exact if its norm is below `2 ^ (normBits - 1)`, else rounded to the finest
exponent keeping the norm below `2 ^ (normBits - 1)`. -/
def ofPoly (p : Poly) : Option Ball :=
  ofPolyAt p (max p.exp (p.exp + ((Nat.log2 (l1 p.coef) : Int) + 2 - normBits)))

/-- The midpoint as an exact polynomial. -/
def midPoly (b : Ball) : Poly := ⟨b.degs, b.exp, b.mid.map fun w => (Word.dec w).toInt⟩

/-- Shift right by `t` bits (the exponent grows by `t`): norm and error grow by one unit per
coefficient. From `t = 63` on, the whole midpoint moves into the error. -/
def coarsen (b : Ball) (t : Nat) : Ball :=
  if t = 0 then b
  else if t < 63 then
    ⟨b.degs, b.exp + t, b.mid.map fun w => Word.enc (Word.dec w >>> t.toInt64),
      b.norm / 2 ^ t + size b.degs, (b.err + 2 ^ t - 1) / 2 ^ t + size b.degs⟩
  else ⟨b.degs, b.exp + t, #[], 0, (b.err + b.norm + 2 ^ t - 1) / 2 ^ t⟩

/-- `b` coarsened until its norm is below `2 ^ bits` (if the new norm still is not, `none`). -/
def reduce (b : Ball) (bits : Nat) : Option Ball :=
  if b.norm < 2 ^ bits then some b else
  let c := coarsen b (Nat.log2 b.norm + 2 - bits)
  if c.norm < 2 ^ bits then some c else none

/-- `|dec w|` as a natural number (through `UInt64`, no big integers). -/
@[inline] def absW (w : Nat) : Nat :=
  let x := Word.dec w
  if x < 0 then (-x).toUInt64.toNat else x.toUInt64.toNat

/-- `acc + Σ |dec mid[k]|` over the next `n` indices `k`. -/
def l1Loop (mid : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, k, acc => l1Loop mid n (k + 1) (acc + absW (mid.getD k Word.zero))

/-- The l1 norm of the words. -/
def l1w (mid : Array Nat) : Nat := l1Loop mid mid.size 0 0

/-- The shift that brings an l1 norm `n` below `2 ^ (normBits - 1)`. -/
def normShift (n : Nat) : Nat := if n < 2 ^ (normBits - 1) then 0 else Nat.log2 n + 2 - normBits

/-! ### The kernel: a matrix in one variable -/

/-- Adds `W[k * d1 + j] * x` to `acc[(base + k) * S + r]` for the next `n` rows `k`. -/
def rowAdd (W : Array Nat) (x : Int64) (j d1 S r base : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, k, acc =>
    rowAdd W x j d1 S r base n (k + 1) (acc.modify ((base + k) * S + r) fun v =>
      Word.enc (Word.dec v + Word.dec (W.getD (k * d1 + j) Word.zero) * x))

/-- For the next `n` input coefficients `m = (a * d1 + j) * S + r` that are not zero, adds their
column `W[· * d1 + j] * x_m` to the output fibre `(a, ·, r)` (rows `k < d1'`). -/
def fibreLoop (b : Ball) (W : Array Nat) (d1 d1' S : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, m, acc =>
    let x := b.get m
    if x = 0 then fibreLoop b W d1 d1' S n (m + 1) acc
    else fibreLoop b W d1 d1' S n (m + 1)
      (rowAdd W x (m / S % d1) d1 S (m % S) (m / S / d1 * d1') d1' 0 acc)

/-- Rows `k ≤ d'` of `Σ_j W[k (d+1) + j] * x_j` (`W` flattened, columns `j ≤ deg i`), shifted right
by `s` bits (rounded down), in every fibre of variable `i`. `csum` bounds the column sums
`Σ_k |W[k (d+1) + j]|` (so every weight used); the weights stand for real weights within
`werr * 2^-s` of `W * 2^-s`. Needs `norm * csum < 2 ^ 62` (every sum is at most `Σ_m |x_m| csum`)
and `csum < 2 ^ 62`. The sums `T` (unit `2 ^ (exp - s)`) are kept if their l1 norm is below
`2 ^ (normBits - 1)`, else shifted right (rounded down) until it is: the precision follows the
size of the result. -/
def fibreMap (b : Ball) (i d' : Nat) (W : Array Int) (s csum werr : Nat) : Option Ball :=
  let degs := pad b.degs (i + 1)
  let d := deg degs i
  let S := inner degs i
  let out := size degs / (d + 1) * (d' + 1)
  if b.norm * csum < 2 ^ 62 ∧ csum < 2 ^ 62 then
    let Ww := W.map fun w => Word.enc w.toInt64
    let acc := fibreLoop b Ww (d + 1) (d' + 1) S (size degs) 0 (Array.replicate out Word.zero)
    let nT := l1w acc
    let t := normShift nT
    let r := if t = 0 then 0 else out
    let tt := t.toInt64
    some ⟨degs.set! i d', b.exp + t - s,
      if t = 0 then acc else acc.map fun w => Word.enc (Word.dec w >>> tt), nT / 2 ^ t + r,
      (b.err * (csum + werr * (d' + 1)) + werr * (d' + 1) * b.norm + 2 ^ t - 1) / 2 ^ t + r⟩
  else none

/-- The halving matrix `C(j,k) σ^(j-k) 2^(d-j)` (`σ = ±1`) of `z ↦ (σ + z) / 2`, times `2^d`. -/
def halfMatrix (d : Nat) (up : Bool) : Array Int :=
  Array.ofFn (n := (d + 1) * (d + 1)) fun m =>
    let k := m.1 / (d + 1)
    let j := m.1 % (d + 1)
    if k ≤ j then
      (Poly.binom j k : Int) * (if up || (j - k) % 2 == 0 then 1 else -1) * 2 ^ (d - j)
    else 0

/-- `z_i ↦ (± 1 + z_i) / 2`: the child of a tree node (column sums `2 ^ d`: a contraction). -/
def halfShift (b : Ball) (i : Nat) (up : Bool) : Option Ball :=
  let d := deg b.degs i
  fibreMap b i d (halfMatrix d up) d (2 ^ d) 0

/-- The Taylor matrix of `z ↦ c + h z` in degree `d`, times `2 ^ s`, rounded down:
`floor (C(j,k) c^(j-k) h^k 2^s)`. -/
def taylorRound (c h : Dy) (d s : Nat) : Array Int :=
  Array.ofFn (n := (d + 1) * (d + 1)) fun m =>
    let k := m.1 / (d + 1)
    let j := m.1 % (d + 1)
    if k ≤ j then
      shiftInt ((Poly.binom j k : Int) * c.man ^ (j - k) * h.man ^ k)
        (-(c.exp * (j - k : Nat) + h.exp * k + s))
    else 0

/-- The largest column sum `Σ_k |W[k (d+1) + j]|` of a flattened `(d+1) × (d+1)` matrix. -/
def colSum (W : Array Int) (d : Nat) : Nat :=
  Nat.fold (d + 1) (fun j _ m => max m
    (Nat.fold (d + 1) (fun k _ acc => acc + (W.getD (k * (d + 1) + j) 0).natAbs) 0)) 0

/-- The bits of `shiftVar`'s operand for `n` coefficients and degree `d` (its weights get
`61 -` these): rounding the operand costs up to one unit per coefficient, rounding the weights one
unit per weight, so the split balances `n * 2 ^ -bits` against `(d + 1) * 2 ^ (bits - 61)`. -/
def shiftBits (n d : Nat) : Nat := min 45 (max 31 ((61 + Nat.log2 n - Nat.log2 (d + 1)) / 2))

/-- `z_i ↦ c + h z_i`: the ball reduced below `2 ^ shiftBits`, the weights rounded to below
`2 ^ (61 - shiftBits)`. Every weight is at most `(|c| + |h|) ^ d < 2 ^ (L d)`. -/
def shiftVar (b : Ball) (i : Nat) (c h : Dy) : Option Ball := do
  let d := deg b.degs i
  let bits := shiftBits (size b.degs) d
  let sum : Dy := ⟨c.man.natAbs, c.exp⟩ + ⟨h.man.natAbs, h.exp⟩
  let L : Int := (Nat.log2 sum.man.natAbs : Int) + 1 + sum.exp
  let s := (((61 - bits : Nat) : Int) - max L 0 * d).toNat
  let W := taylorRound c h d s
  let b ← reduce b bits
  fibreMap b i d W s (colSum W d) 1

/-- The substitution of every variable `i < cs.size`, as `Poly.shiftAll`. -/
def shiftAll (b : Ball) (cs hs : Array Dy) : Option Ball :=
  Nat.fold cs.size (fun i h acc => acc.bind fun b => shiftVar b i cs[i] (hs.getD i ⟨1, 0⟩))
    (some b)

/-! ### Linear combinations -/

/-- The negation (exact; `none` if the norm does not exclude the most negative word). -/
def neg (b : Ball) : Option Ball :=
  if b.norm < 2 ^ 63 then some { b with mid := b.mid.map fun w => Word.enc (-Word.dec w) }
  else none

/-- A dyadic rounded down to a mantissa below `2 ^ 31` in absolute value, and whether it changed
(then the error is below one unit of the new exponent). -/
def roundDy (c : Dy) : Dy × Bool :=
  let t := Nat.log2 c.man.natAbs + 1 - 31
  (⟨c.man >>> t, c.exp + t⟩, t != 0)

/-- Adds `(m * b_k) >>> s` at `rp[k]` for the next `n` coefficients `b_k` that are not zero. -/
def addLoop (b : Ball) (rp : Array Nat) (m st : Int64) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, k, acc =>
    let x := b.get k
    if x = 0 then addLoop b rp m st n (k + 1) acc
    else addLoop b rp m st n (k + 1)
      (acc.modify (rp.getD k 0) fun v => Word.enc (Word.dec v + ((m * x) >>> st)))

/-- `addLoop` in the same layout (`rp[k] = k`). -/
def addLoopId (b : Ball) (m st : Int64) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, k, acc =>
    let x := b.get k
    if x = 0 then addLoopId b m st n (k + 1) acc
    else addLoopId b m st n (k + 1)
      (acc.modify k fun v => Word.enc (Word.dec v + ((m * x) >>> st)))

/-- Adds `(m * mid_k) >>> s` to `out` at the index of `k` in the layout `degs`. -/
def addInto (out : Array Nat) (degs : Array Nat) (m : Int64) (s : Nat) (b : Ball) : Array Nat :=
  if b.degs == degs then addLoopId b m s.toInt64 (size degs) 0 out else
  let fl := pad b.degs degs.size
  addLoop b (remap fl degs) m s.toInt64 (size fl) 0 out

/-- One term `c * b` of a linear combination at the result exponent `e`: its 64-bit multiplier
and shift, its norm and error bounds in units of `2 ^ e`. The error is that of the ball times the
weight, and of the weight's rounding on the ball; a term far below the result's unit (a shift of 63
or more) goes into the error whole. -/
def termPlan (c : Dy) (exact : Bool) (b : Ball) (e : Int) : Int × Nat × Nat × Nat :=
  let et := c.exp + b.exp
  let wn := c.man.natAbs * b.norm
  let we := c.man.natAbs * b.err + (if exact then 0 else b.norm + b.err)
  if e ≤ et then
    let t := (et - e).toNat
    (c.man * 2 ^ t, 0, wn * 2 ^ t, we * 2 ^ t)
  else
    let t := (e - et).toNat
    if t < 63 then (c.man, t, wn / 2 ^ t + size b.degs, (we + 2 ^ t - 1) / 2 ^ t + size b.degs)
    else (0, 0, 0, (wn + we + 2 ^ t - 1) / 2 ^ t)

/-- A term `(c, b)` prepared for `lin`: kept if `|c| * norm < 2 ^ 62`, else the weight rounded to
31 bits (the flag says whether it stayed exact) and the ball reduced so that the product fits. -/
def linPrep (cb : Dy × Ball) : Option (Dy × Bool × Ball) :=
  if cb.1.man.natAbs * cb.2.norm < 2 ^ 62 then some (cb.1, true, cb.2) else
  let r := roundDy cb.1
  (reduce cb.2 (62 - (Nat.log2 r.1.man.natAbs + 1))).map fun b => (r.1, !r.2, b)

/-- The joined layout of the terms. -/
def linDegsB (ts : Array (Dy × Bool × Ball)) : Array Nat :=
  Nat.fold ts.size (fun t _ acc => join acc ts[t].2.2.degs) #[]

/-- The result exponent: the finest `c.exp + b.exp` of a nonzero term, then coarser until the
norm fits in about 61 bits. -/
def linExpB (ts : Array (Dy × Bool × Ball)) : Int :=
  let e0 : Int := (Nat.fold ts.size (fun t _ (acc : Option Int) =>
    if ts[t].1.man = 0 then acc else
    some (min (acc.getD (ts[t].1.exp + ts[t].2.2.exp)) (ts[t].1.exp + ts[t].2.2.exp))) none).getD 0
  let big : Nat := Nat.fold ts.size (fun t _ acc => acc +
    ts[t].1.man.natAbs * ts[t].2.2.norm * 2 ^ (ts[t].1.exp + ts[t].2.2.exp - e0).toNat) 0
  if big < 2 ^ 61 then e0 else e0 + (Nat.log2 big : Int) - 60

/-- The plans of the terms at the exponent `e`. -/
def linPlans (ts : Array (Dy × Bool × Ball)) (e : Int) : Array (Int × Nat × Nat × Nat) :=
  Array.ofFn (n := ts.size) fun t => termPlan ts[t].1 ts[t].2.1 ts[t].2.2 e

/-- The sum of prepared terms in the layout `degs` at the exponent `e`, if it fits. -/
def linCore (ts : Array (Dy × Bool × Ball)) (degs : Array Nat) (e : Int) : Option Ball :=
  let plans := linPlans ts e
  let norm := Nat.fold ts.size (fun t _ acc => acc + plans[t]!.2.2.1) 0
  let err := Nat.fold ts.size (fun t _ acc => acc + plans[t]!.2.2.2) 0
  if norm < 2 ^ 62 ∧ Nat.all ts.size (fun t _ => plans[t]!.1.natAbs < 2 ^ 62) then
    let out := Nat.fold ts.size (fun t _ out =>
      if plans[t]!.1 = 0 then out
      else addInto out degs plans[t]!.1.toInt64 plans[t]!.2.1 ts[t].2.2)
      (Array.replicate (size degs) Word.zero)
    reduce ⟨degs, e, out, l1w out, err⟩ normBits
  else none

/-- `Σ_t c_t b_t` in the joined layout (as `Poly.lin`): weights rounded to 31 bits, balls reduced
below `2 ^ 31`; the result exponent is the finest at which the sum fits in 62 bits. -/
def lin (ts : Array (Dy × Ball)) : Option Ball := do
  let ts ← ts.mapM linPrep
  linCore ts (linDegsB ts) (linExpB ts)

/-- The sum. -/
def add (a b : Ball) : Option Ball := lin #[(⟨1, 0⟩, a), (⟨1, 0⟩, b)]

/-- The difference. -/
def sub (a b : Ball) : Option Ball := lin #[(⟨1, 0⟩, a), (⟨-1, 0⟩, b)]

/-- The product with a dyadic. -/
def scale (c : Dy) (b : Ball) : Option Ball := lin #[(c, b)]

/-! ### Products -/

/-- The indices `k < n` (from `k`) of the nonzero coefficients of `b`, appended to `acc`. -/
def nonzeros (b : Ball) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, k, acc => nonzeros b n (k + 1) (if b.get k = 0 then acc else acc.push k)

/-- Adds `x * q_k` at `base + rq[k]` for the listed indices `k = nz[t]`, `t` from `t` on. -/
def mulRow (q : Ball) (rq nz : Array Nat) (x : Int64) (base : Nat) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, t, acc =>
    let k := nz.getD t 0
    mulRow q rq nz x base n (t + 1)
      (acc.modify (base + rq.getD k 0) fun v => Word.enc (Word.dec v + x * q.get k))

/-- For the next `n` coefficients `p_k` that are not zero, adds the row `p_k * q`. -/
def mulLoop (p q : Ball) (rp rq nz : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, k, acc =>
    let x := p.get k
    if x = 0 then mulLoop p q rp rq nz n (k + 1) acc
    else mulLoop p q rp rq nz n (k + 1) (mulRow q rq nz x (rp.getD k 0) nz.size 0 acc)

/-- The norms' bits `bp`, `bq` after reduction so that `bp + bq ≤ 62`: unchanged if they fit, else
the larger reduced to what the smaller leaves if the smaller has at most 31, else both to 31. -/
def mulBits (bp bq : Nat) : Nat × Nat :=
  if bp + bq ≤ 62 then (bp, bq)
  else if bp ≤ 31 then (bp, 62 - bp)
  else if bq ≤ 31 then (62 - bq, bq)
  else (31, 31)

/-- The product of balls whose norms' product is below `2 ^ 62` (as `Poly.mul`). -/
def mulCore (p q : Ball) : Option Ball :=
  let n := max p.degs.size q.degs.size
  let dp := pad p.degs n
  let dq := pad q.degs n
  let dr := Layout.add dp dq
  let nz := nonzeros q (size dq) 0 #[]
  let mid := mulLoop p q (remap dp dr) (remap dq dr) nz (size dp) 0
    (Array.replicate (size dr) Word.zero)
  reduce ⟨dr, p.exp + q.exp, mid, l1w mid,
    p.err * q.norm + p.norm * q.err + p.err * q.err⟩ normBits

/-- The product (as `Poly.mul`): the factors reduced so that the norms' product is below
`2 ^ 62`. -/
def mul (p q : Ball) : Option Ball := do
  let bs := mulBits (Nat.log2 p.norm + 1) (Nat.log2 q.norm + 1)
  let p ← reduce p bs.1
  let q ← reduce q bs.2
  mulCore p q

/-! ### Division by a power of one variable -/

/-- The coefficients of degree at least `k` in `z_i`, divided by `z_i ^ k` (as `Poly.dropBelow`;
an enclosure of the exact quotient when the enclosed polynomial is divisible by `z_i ^ k`). -/
def dropBelow (b : Ball) (i k : Nat) : Ball :=
  let degs := pad b.degs (i + 1)
  let d := deg degs i
  let d' := d - k
  let S := inner degs i
  ⟨degs.set! i d', b.exp,
    build3 (outer degs i) (d' + 1) S fun a j r =>
      if k + j ≤ d then b.mid.getD ((a * (d + 1) + (k + j)) * S + r) Word.zero else Word.zero,
    b.norm, b.err⟩

/-! ### Bounds -/

/-- `max x 0` of a word's value `x`, as a natural number. -/
@[inline] def posW (w : Nat) : Nat :=
  let x := Word.dec w
  if x < 0 then 0 else x.toUInt64.toNat

/-- `max (-x) 0` of a word's value `x`, as a natural number. -/
@[inline] def negW (w : Nat) : Nat :=
  let x := Word.dec w
  if x < 0 then (-x).toUInt64.toNat else 0

/-- Rust's cube-bound sum of the midpoint (as `Poly.boundSum`; of the negated midpoint for
`neg`), in natural numbers: `|x|` where some exponent is odd, else `max (±x) 0`. -/
def boundSum (b : Ball) (neg : Bool) : List Nat → Nat → Bool → Nat
  | [], off, odd =>
    let w := b.mid.getD off Word.zero
    if odd then absW w else if neg then negW w else posW w
  | d :: ds, off, odd => Nat.fold (d + 1) (fun j _ acc =>
      acc + boundSum b neg ds (off + j * sizeL ds) (odd || j % 2 == 1)) 0

/-- An upper bound on the cube: Rust's bound of the midpoint plus the error radius. -/
def upper (b : Ball) : Dy :=
  ⟨(boundSum b false b.degs.toList 0 false : Int) + min (b.get 0).toInt 0 + b.err, b.exp⟩

/-- A lower bound on the cube: minus Rust's bound of the negated midpoint, minus the error
radius. -/
def lower (b : Ball) : Dy :=
  Dy.neg ⟨(boundSum b true b.degs.toList 0 false : Int) + min (-(b.get 0).toInt) 0 + b.err, b.exp⟩

/-- `max x 1`. -/
def maxOne (x : Dy) : Dy := if Dy.ble x ⟨1, 0⟩ then ⟨1, 0⟩ else x

/-- An upper bound on the box where the variables `i` with `rad[i]` lie in `[lo[i], hi[i]]`
(`0 ≤ lo[i]`) and the others in `[-1, 1]`: `Poly.crudeUpper` of the midpoint (reduced below
`2 ^ 31`) plus the error radius times the largest monomial `Π max(1, hi_i)^(deg i)`. -/
def crudeUpper (b : Ball) (rad : Array Bool) (lo hi : Array Dy) : Option Dy := do
  let b ← reduce b 31
  let M := Nat.fold b.degs.size (fun i _ (acc : Dy) =>
    if rad.getD i false then acc * (maxOne (hi.getD i 0)).pow (deg b.degs i) else acc) ⟨1, 0⟩
  pure (Poly.crudeUpper (midPoly b) rad lo hi + ⟨b.err, b.exp⟩ * M)

/-! ### Examples (kernel-checked) -/

/-- `1 - 2 z₀ + z₀²` as an exact ball (error 0): its cube bounds are the exact engine's, `4` and
`-1`. -/
example : ((ofPolyAt (Poly.mk #[2] 0 #[1, -2, 1]) 0).map fun b => (b.upper, b.lower, b.err)) =
    some (⟨4, 0⟩, ⟨-1, 0⟩, 0) := by decide +kernel

/-- `z₀ / 2` at the finer exponent `-3`: the word `4`, exact. At the coarser exponent `1` it rounds
down to `0` with error one unit (`2`). -/
example : ((ofPolyAt (Poly.mk #[1] (-1) #[0, 1]) (-3)).map fun b => (b.midPoly, b.err)) =
      some (⟨#[1], -3, #[0, 4]⟩, 0) ∧
    ((ofPolyAt (Poly.mk #[1] (-1) #[0, 1]) 1).map fun b => (b.midPoly, b.err)) =
      some (⟨#[1], 1, #[0, 0]⟩, 2) := by decide +kernel

/-- The upper child in `z₀` of `z₀²`: `(1 + 2 z₀ + z₀²) / 4`, exactly. -/
example : (((ofPolyAt (Poly.mk #[2] 0 #[0, 0, 1]) 0).bind fun b => halfShift b 0 true).map
    fun b => (b.midPoly, b.err)) = some (⟨#[2], -2, #[1, 2, 1]⟩, 0) := by decide +kernel

/-- `(1 + z₀) (1 - z₀) = 1 - z₀²`, exactly. -/
example : (((ofPolyAt (Poly.mk #[1] 0 #[1, 1]) 0).bind fun p =>
    (ofPolyAt (Poly.mk #[1] 0 #[1, -1]) 0).bind fun q => mul p q).map
    fun b => (b.midPoly, b.err)) = some (⟨#[2], 0, #[1, 0, -1]⟩, 0) := by decide +kernel

/-- `3 z₀ - z₁ / 2` as a linear combination of `z₀` and `z₁` (layout `[1, 1]`), exactly. -/
example : (((ofPolyAt (Poly.mk #[1] 0 #[0, 1]) 0).bind fun p =>
    (ofPolyAt (Poly.mk #[0, 1] 0 #[0, 1]) 0).bind fun q => lin #[(⟨3, 0⟩, p), (⟨-1, -1⟩, q)]).map
    fun b => (b.midPoly, b.err)) = some (⟨#[1, 1], -1, #[0, -1, 6, 0]⟩, 0) := by decide +kernel

end Ball

end Nieuwland.HigherDimensions.Arith
