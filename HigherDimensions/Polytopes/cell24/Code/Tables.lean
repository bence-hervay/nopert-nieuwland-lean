import HigherDimensions.Modules.Check.Code.Formula
import HigherDimensions.Polytopes.cell24.Code.Symmetries

/-!
# The 24-cell's tables (core only)

The vertices of `P` and `Q` in the Rust solver's order (`code/nopert4/src/body.rs`): `P` has the
24 points `a eᵢ + b eⱼ`, `i < j`, `(a, b)` running through `(1, 1), (1, -1), (-1, 1), (-1, -1)`;
`Q` has the 8 points `± eᵢ` (`+` first) and the 16 points `(±½, ±½, ±½, ±½)` (bit `i` of the index
set for a minus in coordinate `i`), stored doubled. The symmetries are pose's table of `W(F₄)`
(`symTable2`, doubled). The zoom charts' mirror normals (`normalTables`) are untrusted witness data:
any normal gives a sound check; they equal the solver's so that its certificates check.
-/

namespace Nieuwland.HigherDimensions.cell24.Code

/-- The vertices of `P`, in the solver's order. -/
def pTable : Array (Array Int) := #[
  #[1, 1, 0, 0], #[1, -1, 0, 0], #[-1, 1, 0, 0], #[-1, -1, 0, 0],
  #[1, 0, 1, 0], #[1, 0, -1, 0], #[-1, 0, 1, 0], #[-1, 0, -1, 0],
  #[1, 0, 0, 1], #[1, 0, 0, -1], #[-1, 0, 0, 1], #[-1, 0, 0, -1],
  #[0, 1, 1, 0], #[0, 1, -1, 0], #[0, -1, 1, 0], #[0, -1, -1, 0],
  #[0, 1, 0, 1], #[0, 1, 0, -1], #[0, -1, 0, 1], #[0, -1, 0, -1],
  #[0, 0, 1, 1], #[0, 0, 1, -1], #[0, 0, -1, 1], #[0, 0, -1, -1]]

/-- Twice the vertices of `Q`, in the solver's order. -/
def qTable2 : Array (Array Int) := #[
  #[2, 0, 0, 0], #[-2, 0, 0, 0], #[0, 2, 0, 0], #[0, -2, 0, 0],
  #[0, 0, 2, 0], #[0, 0, -2, 0], #[0, 0, 0, 2], #[0, 0, 0, -2],
  #[1, 1, 1, 1], #[-1, 1, 1, 1], #[1, -1, 1, 1], #[-1, -1, 1, 1],
  #[1, 1, -1, 1], #[-1, 1, -1, 1], #[1, -1, -1, 1], #[-1, -1, -1, 1],
  #[1, 1, 1, -1], #[-1, 1, 1, -1], #[1, -1, 1, -1], #[-1, -1, 1, -1],
  #[1, 1, -1, -1], #[-1, 1, -1, -1], #[1, -1, -1, -1], #[-1, -1, -1, -1]]

/-- The 24-cell's tables for the check. -/
def bodyTables : Check.BodyTables where
  p := pTable
  q := qTable2
  qExp := 1
  syms := symTable2
  symExp := 1

/-- `(a, b, c, d)`. -/
def v4 (a b c d : Int) : Fin 4 → Int := fun | 0 => a | 1 => b | 2 => c | 3 => d

/-- The crossing normals of the zoom charts' chamber edges and rays (`code/nopert4/src/chart.rs`,
`edge_normals`, `ray_normals`; dumped by `code/nopert4/examples/normals_dump.rs`), doubled. -/
def normalTables : Check.NormalTables where
  exp := -1
  edge
    | 0 => [[(v4 0 (-4) 0 0, 2, 0), (v4 4 (-8) 0 0, 1, 1), (v4 4 (-4) 0 0, 0, 2)],
            [(v4 2 (-2) 0 0, 2, 0), (v4 8 (-4) 0 0, 1, 1), (v4 8 0 0 0, 0, 2)],
            [(v4 2 2 0 0, 2, 0), (v4 4 8 0 0, 1, 1), (v4 0 8 0 0, 0, 2)]]
    | 1 => [[(v4 0 (-2) (-2) 0, 2, 0), (v4 4 (-8) (-8) 0, 1, 1), (v4 8 (-8) (-8) 0, 0, 2)]]
    | 2 => [[(v4 1 1 1 1, 2, 0), (v4 6 10 10 10, 1, 1), (v4 0 24 24 24, 0, 2)],
            [(v4 1 (-1) (-1) (-1), 2, 0), (v4 10 (-6) (-6) (-6), 1, 1),
              (v4 24 (-8) (-8) (-8), 0, 2)]]
    | 3 => [[(v4 4 0 4 0, 2, 0), (v4 12 (-4) 16 0, 1, 1), (v4 8 (-8) 16 0, 0, 2)],
            [(v4 0 4 (-4) 0, 2, 0), (v4 4 16 (-12) 0, 1, 1), (v4 8 16 (-8) 0, 0, 2)]]
    | 4 => [[(v4 2 (-2) 2 2, 2, 0), (v4 8 (-16) 12 12, 1, 1), (v4 0 (-32) 16 16, 0, 2)]]
    | 5 => [[(v4 (-6) 6 6 (-18), 2, 0), (v4 (-8) 20 20 (-48), 1, 1), (v4 0 16 16 (-32), 0, 2)]]
  ray
    | 0 => []
    | 1 => []
    | 2 => [v4 8 (-8) 16 0, v4 8 16 (-8) 0, v4 (-6) 6 6 (-18), v4 6 (-6) (-6) (-18),
            v4 8 (-8) (-8) 0]
    | 3 => [v4 0 (-32) 16 16, v4 0 16 (-32) 16, v4 0 16 16 (-32), v4 0 24 24 24,
            v4 24 (-8) (-8) (-8)]

end Nieuwland.HigherDimensions.cell24.Code
