/-!
# A body's tables for the compiled check (core only)

The check of a centrally symmetric 4-polytope `P` reads `P`'s vertices (the outer facet normals of
the polar `Q`, scaled so that `p ⬝ x ≤ 1` on `Q`), `Q`'s vertices and `P`'s symmetries as integer
tables (`BodyTables`); the 24-cell's are in `Polytopes/cell24/Code/Tables.lean`. `Q`'s vertices and
the symmetries are stored scaled by powers of two, so that every entry is an integer.

A triangle of `Q` (a 2-face) is given by two facets `f, g` (vertices of `P`): its vertices are the
vertices `q` of `Q` with `p_f ⬝ q = p_g ⬝ q = 1`, in increasing index (the Rust solver's order,
`code/nopert4/src/body.rs`). The check derives each loop link's triangle from its two facets this
way, so no triangle table is needed; it refuses facet pairs that do not share exactly three
vertices.
-/

namespace Nieuwland.HigherDimensions.Check

/-- A body's integer tables:
* `p`: the vertices of `P` (the facet normals of `Q`), integer coordinates;
* `q`: the vertices of `Q` times `2 ^ qExp`;
* `syms`: the symmetries `g` of `P` (matrices, row-major) times `2 ^ symExp`. -/
structure BodyTables where
  p : Array (Array Int)
  q : Array (Array Int)
  qExp : Nat
  syms : Array (Array Int)
  symExp : Nat

namespace BodyTables

variable (B : BodyTables)

/-- Coordinate `i` of vertex `k` of `P` (`0` outside the table). -/
@[inline] def pv (k i : Nat) : Int := (B.p.getD k #[]).getD i 0

/-- Coordinate `i` of vertex `k` of `Q`, times `2 ^ qExp` (`0` outside the table). -/
@[inline] def qv (k i : Nat) : Int := (B.q.getD k #[]).getD i 0

/-- `2 ^ qExp (p_f ⬝ q_k)`. -/
def dotPQ (f k : Nat) : Int :=
  B.pv f 0 * B.qv k 0 + B.pv f 1 * B.qv k 1 + B.pv f 2 * B.qv k 2 + B.pv f 3 * B.qv k 3

/-- The vertices of `Q` on the facets `f` and `g` (`p ⬝ q = 1` for both), increasing. -/
def commonVerts (f g : Nat) : List Nat :=
  (List.range B.q.size).filter fun k => B.dotPQ f k == 2 ^ B.qExp && B.dotPQ g k == 2 ^ B.qExp

/-- The triangle between the facets `f` and `g`: its three vertices, if the two facets of `Q` share
exactly three vertices. -/
def triangleOf (f g : Nat) : Option (Nat × Nat × Nat) :=
  if f < B.p.size ∧ g < B.p.size then
    match B.commonVerts f g with
    | [a, b, c] => some (a, b, c)
    | _ => none
  else none

/-- Whether facet `g` is the antipode of facet `f` (`p_g = -p_f`). -/
def isAntipode (f g : Nat) : Bool :=
  f < B.p.size && g < B.p.size && (List.range 4).all fun i => B.pv g i == -B.pv f i

end BodyTables

end Nieuwland.HigherDimensions.Check
