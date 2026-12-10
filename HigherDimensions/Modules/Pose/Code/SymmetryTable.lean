import HigherDimensions.Modules.Check.Code.Body

/-!
# Checking a body's table of symmetries (core only)

A symmetry `g` is stored as the 16 integer entries of `2 ^ symExp g`, row-major (`BodyTables.syms`).
`symOkRow B g` checks that `g` is orthogonal (`(2ᵉ g)(2ᵉ g)ᵀ = 4ᵉ I`) and maps every vertex of `P`
(the table `B.p`) to a vertex of `P`; `symDet` is `det (2ᵉ g)`. `Modules/Pose/SymmetryTable.lean`
proves the meaning: a row that passes is a symmetry of `P` (`isSymmetry_symR`). A large table of
small entries is stored as numbers (`decodeRows`), which elaborate at once where a literal of arrays
takes minutes.
-/

namespace Nieuwland.HigherDimensions.Check

/-- The `k` lowest base-`b` digits of `n`, least significant first, each minus `off`. -/
def digitsBase (b off : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | k + 1, n => (((n % b : Nat) : Int) - (off : Int)) :: digitsBase b off k (n / b)

/-- `k` rows of 16 entries stored in `n`, 16 base-`b` digits per row (least significant first). -/
def rowsBase (b off : Nat) : Nat → Nat → List (Array Int)
  | 0, _ => []
  | k + 1, n => (digitsBase b off 16 n).toArray :: rowsBase b off k (n / b ^ 16)

/-- The first `count` rows of a table stored as numbers of `per` rows each (`rowsBase`): a compact
form of a large table of small entries, which a literal of arrays is not. -/
def decodeRows (b off per count : Nat) (code : List Nat) : Array (Array Int) :=
  ((code.flatMap (rowsBase b off per)).take count).toArray

/-- Entry `(i, j)` of a row-major `4 × 4` table row (`0` outside it). -/
@[inline] def ent (g : Array Int) (i j : Nat) : Int := g.getD (4 * i + j) 0

/-- Rows `i` and `j` of `g`, dotted. -/
def rowDot (g : Array Int) (i j : Nat) : Int :=
  ent g i 0 * ent g j 0 + ent g i 1 * ent g j 1 + ent g i 2 * ent g j 2 + ent g i 3 * ent g j 3

/-- `g` is `2 ^ e` times an orthogonal matrix: `g gᵀ = 4 ^ e I`. -/
def isOrthogonalRow (e : Nat) (g : Array Int) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    rowDot g i j == if i = j then 4 ^ e else 0

/-- The `3 × 3` minor of `g` on the rows `1, 2, 3` and the columns `a, b, c`. -/
def minor3 (g : Array Int) (a b c : Nat) : Int :=
  ent g 1 a * (ent g 2 b * ent g 3 c - ent g 2 c * ent g 3 b) -
    ent g 1 b * (ent g 2 a * ent g 3 c - ent g 2 c * ent g 3 a) +
    ent g 1 c * (ent g 2 a * ent g 3 b - ent g 2 b * ent g 3 a)

/-- `det g`, by expansion along the first row. -/
def det4 (g : Array Int) : Int :=
  ent g 0 0 * minor3 g 1 2 3 - ent g 0 1 * minor3 g 0 2 3 + ent g 0 2 * minor3 g 0 1 3 -
    ent g 0 3 * minor3 g 0 1 2

namespace BodyTables

variable (B : BodyTables)

/-- Coordinate `i` of `g` applied to vertex `k` of `P`. -/
def applyRow (g : Array Int) (k i : Nat) : Int :=
  ent g i 0 * B.pv k 0 + ent g i 1 * B.pv k 1 + ent g i 2 * B.pv k 2 + ent g i 3 * B.pv k 3

/-- `2 ^ (-symExp) g` maps every vertex of `P` to a vertex of `P`. -/
def mapsVerticesRow (g : Array Int) : Bool :=
  (List.range B.p.size).all fun k => (List.range B.p.size).any fun k' =>
    (List.range 4).all fun i => B.applyRow g k i == 2 ^ B.symExp * B.pv k' i

/-- `2 ^ (-symExp) g` is a symmetry of `P`. -/
def symOkRow (g : Array Int) : Bool :=
  isOrthogonalRow B.symExp g && B.mapsVerticesRow g

/-- Symmetry `s` of the table passes the checks. -/
def symOk (s : Nat) : Bool := B.symOkRow (B.syms.getD s #[])

/-- `det (2 ^ symExp g)` for symmetry `s` of the table. -/
def symDet (s : Nat) : Int := det4 (B.syms.getD s #[])

/-- Every symmetry of the table passes the checks (one pass over the table). -/
def allSymsOk : Bool := B.syms.toList.all B.symOkRow

end BodyTables

/-- Example: `2 g` for the swap of `e₀` and `e₃` is `2` times an orthogonal matrix, of determinant
`det (2 g) = 2⁴ · (-1)`. -/
example : isOrthogonalRow 1 #[0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0] = true := by decide

example : det4 #[0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0] = -16 := by decide

/-- Example: one row in base 5 with offset 2: digits `2, 2, 2, 3, 2, …` are entries `0, 0, 0, 1, …`.
-/
example : decodeRows 5 2 1 1 [2 * (5 ^ 16 - 1) / 4 + 5 ^ 3] =
    #[#[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by decide

end Nieuwland.HigherDimensions.Check
