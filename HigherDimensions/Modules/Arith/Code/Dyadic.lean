/-!
# Dyadic scalars (run-time code, core only)

`Dy` is the exact dyadic number `man * 2 ^ exp` (no normalisation: equal values may have several
representations). It is the type of the checker's scalars: box centres and half-widths, weights,
bounds. Semantics (`Dy.val : ℝ`) and lemmas are in `HigherDimensions/Modules/Arith/Eval.lean`.

This module imports only Lean core, so that the checker's compiled library does not link Mathlib.
-/

namespace Nieuwland.HigherDimensions.Arith

/-- The dyadic number `man * 2 ^ exp`. -/
structure Dy where
  man : Int
  exp : Int
  deriving Inhabited, Repr, DecidableEq

namespace Dy

instance {n : Nat} : OfNat Dy n := ⟨⟨n, 0⟩⟩

/-- An integer as a dyadic number. -/
def ofInt (n : Int) : Dy := ⟨n, 0⟩

/-- `m * 2 ^ e`. -/
def mk' (m : Int) (e : Int) : Dy := ⟨m, e⟩

def neg (x : Dy) : Dy := ⟨-x.man, x.exp⟩

/-- Sum, at the smaller exponent (exact). -/
def add (x y : Dy) : Dy :=
  if x.exp ≤ y.exp then ⟨x.man + (y.man <<< (y.exp - x.exp).toNat), x.exp⟩
  else ⟨(x.man <<< (x.exp - y.exp).toNat) + y.man, y.exp⟩

def sub (x y : Dy) : Dy := add x (neg y)

def mul (x y : Dy) : Dy := ⟨x.man * y.man, x.exp + y.exp⟩

/-- `x * 2 ^ k`. -/
def mulPow2 (x : Dy) (k : Int) : Dy := ⟨x.man, x.exp + k⟩

def abs (x : Dy) : Dy := ⟨x.man.natAbs, x.exp⟩

/-- `max x 0`. -/
def pos (x : Dy) : Dy := if 0 < x.man then x else ⟨0, x.exp⟩

instance : Add Dy := ⟨add⟩
instance : Sub Dy := ⟨sub⟩
instance : Mul Dy := ⟨mul⟩
instance : Neg Dy := ⟨neg⟩

/-- Whether `x ≤ 0`. -/
def isNonpos (x : Dy) : Bool := decide (x.man ≤ 0)

/-- Whether `0 < x`. -/
def isPos (x : Dy) : Bool := decide (0 < x.man)

/-- Whether `x < 0`. -/
def isNeg (x : Dy) : Bool := decide (x.man < 0)

/-- Whether `x ≤ y`. -/
def ble (x y : Dy) : Bool := (sub x y).isNonpos

/-- Whether `x < y`. -/
def blt (x y : Dy) : Bool := (sub x y).isNeg

/-- `x ^ k`. -/
def pow (x : Dy) (k : Nat) : Dy := ⟨x.man ^ k, x.exp * k⟩

/-- A core `Dyadic` as a `Dy` (`Dyadic.ofOdd n k` is `n * 2 ^ (-k)`). -/
def ofDyadic : Dyadic → Dy
  | .zero => ⟨0, 0⟩
  | .ofOdd n k _ => ⟨n, -k⟩

/-! Examples (kernel-checked): sums align to the smaller exponent, products add exponents, and
comparisons test the sign of the difference. -/

/-- `3/2 + 1 = 5/2`. -/
example : add ⟨3, -1⟩ ⟨1, 0⟩ = ⟨5, -1⟩ := by decide

/-- `(3/2) * (5/4) = 15/8`. -/
example : mul ⟨3, -1⟩ ⟨5, -2⟩ = ⟨15, -3⟩ := by decide

/-- `3/2 < 2`, and `1/2 = 2/4` compare equal (`ble` both ways) although the pairs differ. -/
example : blt ⟨3, -1⟩ ⟨2, 0⟩ = true ∧ ble ⟨1, -1⟩ ⟨2, -2⟩ = true ∧ ble ⟨2, -2⟩ ⟨1, -1⟩ = true := by
  decide

end Dy

end Nieuwland.HigherDimensions.Arith
