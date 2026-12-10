/-!
# Root certificates (core only)

The data of one root box's certificate (`code/nopert4/src/cert.rs`, `cell.rs`): the tree of dyadic
halvings of the root box and, at each leaf, the proof of the leaf's cell. The chart kind and the
root box come from the atlas (`atlasRoot`), only the tree is certificate data. The zones are the
chart system's (`Z`, `Charts.Zone` for the 24-cell).

- `Tree.split i lo hi`: the cell is halved in variable `i`, `lo` and `hi` are the certificates of
  the lower and upper halves. So the leaves tile the root box by construction.
- `LeafProof.loop facets witnesses`: an antipodal path of facets `F₀, …, F_k` of `Q` (`F_k = -F₀`),
  consecutive ones sharing a triangle, and one witness point per triangle (Rust stores the triangles
  too; they are determined by the facets).
- `LeafProof.trace g`: the symmetry number `g` (Rust's group order) has `tr(Φ g) > tr Φ` on
  the cell.
- `LeafProof.outside`: the cell misses the chamber.
- `LeafProof.covered zone`: the cell lies in a zone handed to finer charts.

The numbers are dyadic (`Dyadic`, Lean core). Nothing here is trusted: `checkRoot` checks every
condition the soundness proof uses (sums, signs, sizes, indices).
-/

namespace Nieuwland.HigherDimensions.Check

/-- The base point of a witness in its triangle (`Witness` in cell.rs, without the corrections):
* `fixed lam`: `λ₀ q_a + λ₁ q_b + λ₂ q_c` for the triangle's vertices `a < b < c`, with `λ ≥ 0`,
  `Σ λ = 1`;
* `segment normal apex sign kappa`: a point of the segment where the hyperplane `ν^⊥` of the chart's
  mirror normal `ν = normals[normal]` crosses the triangle: with the apex `a` (the vertex number
  `apex` of the triangle) and the other two vertices `b, c`, the combination
  `(κ₀ N₁ + κ₁ N₂) / (κ₀ D₁ + κ₁ D₂)` of the crossing points `N₁ / D₁` on the edge `ab` and
  `N₂ / D₂` on `ac`: `N₁ = sg ((ν ⬝ q_a) q_b - (ν ⬝ q_b) q_a)`, `D₁ = sg (ν ⬝ q_a - ν ⬝ q_b)`,
  `sg = sign`. -/
inductive WitnessBase
  | fixed (lam : Dyadic × Dyadic × Dyadic)
  | segment (normal apex : Nat) (sign : Int) (kappa : Dyadic × Dyadic)

/-- A witness: a base point plus the corrections `Σⱼ Mⱼ(z) (ζⱼ₀ q_a + ζⱼ₁ q_b + ζⱼ₂ q_c)` with the
chart's correction monomials `Mⱼ` and `Σₖ ζⱼₖ = 0` (for a segment base multiplied by its denominator
`κ₀ D₁ + κ₁ D₂`). -/
structure Witness where
  base : WitnessBase
  zeta : Array (Dyadic × Dyadic × Dyadic)

/-- The proof of one leaf cell (`Z`: the zones). -/
inductive LeafProof (Z : Type)
  | loop (facets : Array Nat) (witnesses : Array Witness)
  | trace (g : Nat)
  | outside
  | covered (zone : Z)

/-- The tree of halvings of a root box with the proofs at its leaves. -/
inductive Tree (Z : Type)
  | leaf (proof : LeafProof Z)
  | split (var : Fin 6) (lo hi : Tree Z)

/-- The number of leaves of a tree. -/
def Tree.leaves {Z : Type} : Tree Z → Nat
  | .leaf _ => 1
  | .split _ lo hi => lo.leaves + hi.leaves

end Nieuwland.HigherDimensions.Check
