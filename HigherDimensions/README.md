# Rupertness in every dimension, in Lean

**The hypercube, the cross-polytope, and the regular simplex are Rupert in every dimension d ≥ 2.** These are the
higher-dimensional generalisations of the cube, the octahedron, and the tetrahedron. From 5D on they are the only
regular polytopes, so **every regular polytope of dimension 5 or more is Rupert**. (In 3D all five Platonic
solids are Rupert, which the 3D part of this repository proves too. In 4D, the 24-cell, the 600-cell, and the
120-cell are open.)

Each is one theorem for all d at once, proved by induction on the dimension, not dimension by dimension. The
proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
`native_decide` and no computation outside Lean's kernel.

## What you need to trust

Surprisingly little has to be trusted beyond Mathlib. The definitions translate the definition of Rupertness in
ℝᵈ line by line. They are in two short files of [`Definitions/`](Definitions/), 73 lines, mostly comments, and these
are the lines that matter.

From [`Definitions/Polytopes.lean`](Definitions/Polytopes.lean): a polytope is the convex hull of finitely many
points of ℝᵈ.

```lean
structure Polytope (d : ℕ) where
  vertices : Finset (Fin d → ℝ)

def Polytope.hull {d : ℕ} (P : Polytope d) : Set (Fin d → ℝ) :=
  convexHull ℝ (P.vertices : Set (Fin d → ℝ))
```

From [`Definitions/Rupertness.lean`](Definitions/Rupertness.lean): `plug` fits through `hole` if, for some
rotations R₁ and R₂ and a shift t, the shadow of the turned plug, shifted by t, lies in the interior of the shadow
of the turned hole. Here `SO(d)` is Mathlib's group of rotations, and `proj` drops the last coordinate. A polytope
is Rupert if it fits through itself.

```lean
def Polytope.FitsThrough {d : ℕ} (plug hole : Polytope d) : Prop :=
  ∃ R₁ ∈ SO(d), ∃ R₂ ∈ SO(d), ∃ t : Fin (d - 1) → ℝ,
    {proj (R₁ *ᵥ x) + t | x ∈ plug.hull} ⊆ interior {proj (R₂ *ᵥ x) | x ∈ hole.hull}

def Polytope.IsRupert {d : ℕ} (P : Polytope d) : Prop :=
  P.FitsThrough P

def Polytope.IsNopert {d : ℕ} (P : Polytope d) : Prop :=
  ¬ P.IsRupert
```

For d = 3 these are the definitions of lean-new's [`Definitions/`](../Definitions/), where `proj` is called
`projXY`. [`Checks.lean`](Checks.lean) has small sanity checks of the definitions.

## What is proved

Each polytope has a `Definition.lean` and a `Result.lean`. The hypercube,
[`Polytopes/Hypercube/Definition.lean`](Polytopes/Hypercube/Definition.lean), is the convex hull of the 2ᵈ points
(±1, …, ±1):

```lean
noncomputable def polytope (d : ℕ) : Polytope d where
  vertices := Fintype.piFinset fun _ => {-1, 1}
```

and [`Polytopes/Hypercube/Result.lean`](Polytopes/Hypercube/Result.lean) proves that it is Rupert in every
dimension:

```lean
theorem isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert
```

The cross-polytope ([`Definition.lean`](Polytopes/CrossPolytope/Definition.lean),
[`Result.lean`](Polytopes/CrossPolytope/Result.lean)) is the hull of the 2d points ±eᵢ. The regular simplex
([`Definition.lean`](Polytopes/Simplex/Definition.lean), [`Result.lean`](Polytopes/Simplex/Result.lean)) is the
hull of the unit vectors eᵢ and the point c (1, …, 1) with c = (1 − √(d + 1)) / d. Both have the same theorem,
`isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert`.

## How the proofs go

- **Hypercube and cross-polytope.** A staircase of rotations in the planes of neighbouring coordinates, built by
  induction on d. It keeps every axis's image on the screen shorter than 1 in the ℓ₁ norm. For the cross-polytope,
  the plug is turned and the hole stays put; for the hypercube, the hole is turned and the plug stays put. There is
  no translation. ([`Modules/Staircase.lean`](Modules/Staircase.lean), [`Modules/UnitBalls.lean`](Modules/UnitBalls.lean))
- **Simplex.** The hole is seen along a vertex, so its shadow is the opposite facet. A small tilt of the plug
  squeezes that facet, and the squeezed facet fits strictly inside the facet. This is proved by induction on the
  facet's vertex count, with one plane rotation per step that levels the base exactly.
  ([`Modules/Squeeze.lean`](Modules/Squeeze.lean), [`Modules/PlaneRotations.lean`](Modules/PlaneRotations.lean))
- **Shared.** [`Modules/Shadows.lean`](Modules/Shadows.lean) holds the criterion that both routes use: an open
  convex set inside the hole's shadow that contains the shadows of the plug's vertices gives a fit.
  [`Modules/Rotations.lean`](Modules/Rotations.lean) holds facts about orthogonal matrices.

The margins are positive in every dimension but tiny, so these witnesses prove Rupertness without bounding the
Nieuwland number usefully.

## Checking

This is a Lake package of its own, so the 3D library and its proofs stay untouched by it. It uses the same Lean
toolchain and Mathlib (v4.34.1) as the 3D part. From this directory:

```sh
lake exe cache get   # Mathlib's prebuilt files, in a fresh clone
lake build
```

With Mathlib built, the whole package builds in a few minutes, and an incremental build takes about 15 s. To see the axioms, run `#print axioms` on
`Nieuwland.HigherDimensions.Hypercube.isRupert`, `Nieuwland.HigherDimensions.CrossPolytope.isRupert`, and
`Nieuwland.HigherDimensions.Simplex.isRupert`. Each gives `[propext, Classical.choice, Quot.sound]`.
