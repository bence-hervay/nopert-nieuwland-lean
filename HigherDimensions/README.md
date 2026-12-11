# Rupertness in every dimension, in Lean

**The hypercube, the cross-polytope, and the regular simplex are Rupert in every dimension d ≥ 2.** These are the
higher-dimensional generalisations of the cube, the octahedron, and the tetrahedron. From 5D on they are the only
regular polytopes, so **every regular polytope of dimension 5 or more is Rupert**. (In 3D all five Platonic
solids are Rupert, which the 3D part of this repository proves too. In 4D, the 24-cell is a Nopert, below; the
600-cell and the 120-cell are open.)

Each is one theorem for all d at once, proved by induction on the dimension, not dimension by dimension. The
proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
`native_decide` and no computation outside Lean's kernel.

**The 24-cell is a Nopert**: it does not fit through itself ([below](#the-24-cell-is-a-nopert)). That proof checks
a large certificate with compiled code.

## What you need to trust

Surprisingly little has to be trusted beyond Mathlib. The definitions translate the definition of Rupertness in
ℝᵈ line by line. They are in three short files of [`Definitions/`](Definitions/), 98 lines, mostly comments, and
these are the lines that matter.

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

From [`Definitions/Nieuwland.lean`](Definitions/Nieuwland.lean): the polytope scaled by c, and the Nieuwland number
ν(P), the supremum of the scales c > 0 at which the scaled copy fits through P.

```lean
noncomputable def Polytope.smul {d : ℕ} (c : ℝ) (P : Polytope d) : Polytope d where
  vertices := P.vertices.image (c • ·)

noncomputable def Polytope.nieuwland {d : ℕ} (P : Polytope d) : ℝ :=
  sSup {c : ℝ | 0 < c ∧ (P.smul c).FitsThrough P}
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

The same file proves that the hypercube scaled by 1 + 27·9⁻ᵈ fits through it, so **ν(hypercube) ≥ 1 + 27·9⁻ᵈ in
every dimension d ≥ 2**:

```lean
theorem fitsThrough_smul (d : ℕ) (hd : 2 ≤ d) :
    ((polytope d).smul (1 + 27 / 9 ^ d)).FitsThrough (polytope d)

theorem le_nieuwland (d : ℕ) (hd : 2 ≤ d) : 1 + 27 / 9 ^ d ≤ (polytope d).nieuwland
```

The fit uses the staircase `staircase c s n`, a rotation of ℝⁿ⁺¹ built from n plane turns with free angles
([`Polytopes/Hypercube/Staircase.lean`](Polytopes/Hypercube/Staircase.lean); `tiltUp` and `screenLength` are in
[`Modules/Staircase.lean`](Modules/Staircase.lean)). The scaled hypercube passes when every axis has screen length
below 1 / scale, where the screen length of an axis is the ℓ₁ length of its shadow. Two theorems bound how far
this family goes, with d = n + 1:

```lean
theorem exists_staircase_mul_screenLength_lt (n : ℕ) (hn : 1 ≤ n) :
    ∃ c s : ℕ → ℝ, (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      ∀ k, (1 + 27 / 9 ^ (n + 1)) * screenLength (staircase c s n) k < 1

theorem staircase_exists_lt_mul_screenLength (n : ℕ) (hn : 1 ≤ n) (c s : ℕ → ℝ)
    (hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1) :
    ∃ k, 1 < (1 + 81 / 9 ^ (n + 1)) * screenLength (staircase c s n) k
```

Some angles reach the scale 1 + 27·9⁻ᵈ, and no angles reach 1 + 81·9⁻ᵈ. So for this construction ν − 1 stays
between 27·9⁻ᵈ and 81·9⁻ᵈ: it shrinks like 9⁻ᵈ, with base exactly 9. An upper bound for the true ν of the
hypercube is open.

**The constant, exactly.** [`Polytopes/Hypercube/Limit.lean`](Polytopes/Hypercube/Limit.lean) defines the best
scale of this construction, `staircaseScale n`: the supremum of the scales μ > 0 at which some angles give every
axis screen length below 1 / μ, the test above. Times 9ᵈ, its excess over 1 tends to a constant C made of two
sequences:

* x₀ = 0 and xₖ₊₁ = 2xₖ + √(1 + xₖ²); γ is the limit of xₖ / 3ᵏ (they increase; in Lean γ is their
  supremum). γ = 0.38533 65491…
* a₀ = 1, and aₖ₊₁ is the root in (0, aₖ) of y (3 − y²) / (1 + y²) = aₖ (there is exactly one; in Lean aₖ₊₁ is
  the infimum of such roots). h is the limit of 3ᵏ aₖ (they increase; in Lean h is their supremum).
  h = 1.28048 61127…
* C = (9 / 2) (h / γ)².

```lean
theorem tendsto_staircaseScale :
    Tendsto (fun n => (staircaseScale n - 1) * 9 ^ (n + 1)) atTop (𝓝 Limit.C)
```

So, with d = n + 1, the staircase's ν is 1 + (C + o(1)) 9⁻ᵈ. The same file proves the first 100 decimals of C:

```lean
theorem C_digits :
    let N : ℕ := 49 * 10 ^ 100 + 6914708326_6412288965_3707164613_0192200283_9783632278 * 10 ^ 50
      + 1151824745_9681179643_5801240423_2205828647_4920694291
    (N : ℝ) < 10 ^ 100 * C ∧ 10 ^ 100 * C < N + 1
```

that is,

C = 49.69147 08326 64122 88965 37071 64613 01922 00283 97836 32278
11518 24745 96811 79643 58012 40423 22058 28647 49206 94291…

Beside them, in the namespace `Limit`: `a_succ` (aₖ₊₁ is the unique root in (0, aₖ)), `tendsto_x` (γ is the
limit of xₖ / 3ᵏ), `tendsto_a` (h is the limit of 3ᵏ aₖ), and the check `a_one : a 1 = √2 - 1`.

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
- **The hypercube's ν.** The same staircase, with the first turn at 45° and every later turn chosen so that its new
  axis has screen length exactly 1 − 27·9⁻ᵈ. For the other bound, the last axis forces the later turns to add at
  least about √(2x) to the screen lengths at the scale 1 + x, each turn roughly triples that, and the first two
  axes need it below √2 − 1 at the end. A scale that fits is at most d, so ν is finite.
  ([`Polytopes/Hypercube/Proof/`](Polytopes/Hypercube/Proof/))
- **The limit C and its digits.** Fix every later turn so that its new axis has screen length exactly
  m = √(1 − σ²), with σ = κ·3⁻ⁿ. The screen length still to come after each turn then follows one recursion. It
  grows like σ·xⱼ while it is small, each step roughly tripling it. Near the end it climbs the levels aₖ in reverse,
  since one step takes aₖ₊₁ to about aₖ. The first two axes need it below a₁ = √2 − 1 at the end. That holds for
  κ = (1 − ε) h / γ and fails, for every choice of the turns, at κ = (1 + ε) h / γ. The scale is 1 / m, and
  (1 / m − 1)·9ᵈ → 9κ² / 2 = (1 ∓ ε)² C. For the digits, Lean's kernel runs 110 steps of whole-number enclosures of
  xₖ and aₖ (Newton's method proposes them; whole-number arithmetic checks each step). It then uses
  γ ≤ xₖ / 3ᵏ + 3 / (16·3ᵏ xₖ) and h ≤ 3ᵏ aₖ (1 + aₖ²). This is `decide +kernel`, about 0.2 s of kernel time,
  with no `native_decide`. ([`Proof/Sequences.lean`](Polytopes/Hypercube/Proof/Sequences.lean),
  [`Proof/Orbit.lean`](Polytopes/Hypercube/Proof/Orbit.lean),
  [`Proof/Asymptotics.lean`](Polytopes/Hypercube/Proof/Asymptotics.lean),
  [`Proof/Digits.lean`](Polytopes/Hypercube/Proof/Digits.lean))

The margins of the Rupertness witnesses are positive in every dimension but tiny. For the hypercube, other angles
of the same staircase give the margin 27·9⁻ᵈ, a lower bound for ν (above). For the cross-polytope and the
simplex, no useful bound for ν is proved.

## Checking

This is a Lake package of its own, so the 3D library and its proofs stay untouched by it. It uses the same Lean
toolchain and Mathlib (v4.34.1) as the 3D part. From this directory:

```sh
lake exe cache get   # Mathlib's prebuilt files, in a fresh clone
lake build
```

With Mathlib's prebuilt files, the package builds in under two minutes on 8 cores (about 9 CPU-minutes), and an
incremental build takes about 15 s. A plain `lake build` leaves out the 24-cell's certificate and its final
theorem; they have a target of their own ([below](#checking-the-24-cell)). To see the axioms, run `#print axioms` on
`Nieuwland.HigherDimensions.Hypercube.isRupert`, `Nieuwland.HigherDimensions.CrossPolytope.isRupert`, and
`Nieuwland.HigherDimensions.Simplex.isRupert`, and on the hypercube's `fitsThrough_smul`, `le_nieuwland`,
`exists_staircase_mul_screenLength_lt`, `staircase_exists_lt_mul_screenLength`, `tendsto_staircaseScale`,
`Limit.C_digits`, `Limit.a_succ`, `Limit.tendsto_x`, `Limit.tendsto_a`, and `Limit.a_one`. Each gives
`[propext, Classical.choice, Quot.sound]`.

## The 24-cell is a Nopert

<img src="../docs/images/cell24.png" width="360" alt="The 24-cell in a 4D perspective, in blue on black: its 24 vertices, its 96 edges, and its triangles drawn faintly">

**The 24-cell does not fit through itself.** It is the regular 4-dimensional polytope with 24 vertices, 96
edges, 96 triangles, and 24 octahedral cells (above, in a 4D perspective).
[`Polytopes/cell24/Definition.lean`](Polytopes/cell24/Definition.lean) defines it as the convex hull of the 24
points ±eᵢ ± eⱼ (the permutations of (±1, ±1, 0, 0)), listed one by one, and
[`Polytopes/cell24/Result.lean`](Polytopes/cell24/Result.lean) proves, in the namespace
`Nieuwland.HigherDimensions.cell24` and with no hypothesis,

```lean
theorem isNopert : polytope.IsNopert
```

With the definitions above for d = 4: no rotations R₁ and R₂ in SO(4) and no shift t in ℝ³ put the shadow of
the turned 24-cell, shifted by t, into the interior of the shadow of the other turned 24-cell.

### What is trusted

The definitions are the ones above. The proof has two parts.

* **The theory, checked by Lean's kernel.** The proof reduces a fit to finitely many boxes of parameters and
  proves two theorems: if a certificate checker accepts every box, the 24-cell is a Nopert
  (`cell24.Proof.isNopert_of_rootOK`), and the checker is sound (`cell24.Proof.step_sound`). Both use only
  Lean's three axioms.
* **The certificate, checked by compiled code.** The checker runs on the certificate's data in 134 chunk
  theorems, each proved by `native_decide`: Lean compiles the checker, runs it, and records its answer as one
  axiom per chunk, `Certificates.cell24.chunkNNNN._native.native_decide.ax_1_1`, which states that the checker
  accepts that chunk's data.

So `#print axioms Nieuwland.HigherDimensions.cell24.isNopert` lists `propext`, `Classical.choice`,
`Quot.sound`, and these 134 chunk axioms, nothing else. Trusted besides Lean's kernel, then: Lean's compiler with
its C backend, which run the checker, as for the Noperts of the 3D part.

An audit in Lean ([`Modules/Certificate/Audit.lean`](Modules/Certificate/Audit.lean), run by
[`scripts/cell24/audit.py`](scripts/cell24/audit.py)) checks this. The result's axioms must be Lean's three and
one `native_decide` axiom per chunk theorem, each stating exactly `checkChunk magicCRT1 step lo hi data = true`
with `data` a string literal of its own module, and the chunks' ranges must be the manifest's, in order. The code
the checker runs may not use `implemented_by`, `extern`, `opaque`, or `partial`, and no other axiom may be
declared. The certificate's modules may import only Lean's core and the checker's code, and must be exactly what
the generator writes. With `data`, every chunk's data must have the manifest's size and SHA-256.

### How the proof goes

* **Reduction** ([`Proof/Reduction.lean`](Polytopes/cell24/Proof/Reduction.lean)). A fit with rotations R₁ and
  R₂ makes the 24-cell fit through its own image under Φ = R₂ᵀR₁. Composed with a reflection that maps the
  24-cell to itself, Φ becomes an *improper* orthogonal map (determinant −1) that fits as well.
* **Criteria** ([`Modules/NoFit/`](Modules/NoFit/)). A reflection never fits. Nor does Φ if it has an
  *antipodal chain*: points y₀, …, y_k of the polar polytope {x | p · x ≤ 1 for every vertex p}, whose images
  under Φ lie in it too, each two consecutive points on a common facet, and so y_k and −y₀. The 24-cell is
  centrally symmetric, so the shift drops out.
* **Cover** ([`Modules/Charts/`](Modules/Charts/), [`Proof/Cover.lean`](Polytopes/cell24/Proof/Cover.lean)).
  Up to the 24-cell's symmetries, every remaining Φ has a normal form, a point of one of the charts
  (parametrisations) of a fundamental region; 463,040 boxes of parameters tile the charts. The certificate halves
  each box into a tree of smaller boxes, and each leaf of the tree gives a reason: an antipodal chain all over
  the leaf; a symmetry showing that Φ is not in normal form there; the leaf lies outside the fundamental region;
  or another chart covers it.
* **Checker** ([`Modules/Check/`](Modules/Check/), [`Modules/Arith/`](Modules/Arith/)). It checks each leaf's
  reason with polynomial bounds over the leaf's box in exact dyadic arithmetic. Its soundness,
  `checkRoot_sound`, is proved once in the kernel.

**The certificate** has 13,946,589 leaves in 134 chunks, 566,181,803 bytes of data in all. Its pieces are
generated Lean modules (`All.lean` and the 134 `Chunks/ChunkNNNN.lean`) and their data (`data/chunk-NNNN.dat`),
566 MB in 269 files, too large for Git. They are the asset
[`HigherDimensions.cell24.tar.xz`](https://github.com/bence-hervay/nopert-nieuwland-lean/releases/download/certificates/HigherDimensions.cell24.tar.xz)
(323 MB) of the release `certificates`, beside the 3D solids' archives.
[`Certificates/cell24/manifest.json`](Certificates/cell24/manifest.json) lists each piece with its size and
SHA-256, and [`Certificates/cell24/manifest.tsv`](Certificates/cell24/manifest.tsv) lists the chunks: number,
first root, end, bytes of data, leaves, and the data's SHA-256.
[`scripts/cell24/gen_modules.py`](scripts/cell24/gen_modules.py) writes the modules from `manifest.tsv`. (Their
comments name it by its path in the repository where the certificate was made, `code/scripts/cell24/lean/`.)

### Checking the 24-cell

From this directory, after `lake exe cache get`:

**Quick: the theory, without the certificate (minutes).** `lake build` builds every module but the
certificate's: the reduction, the criteria, the cover, the checker and its soundness, and the audit. Then

```sh
cat > /tmp/Cell24Axioms.lean <<'LEAN'
import HigherDimensions.Polytopes.cell24.Proof.Nopert
import HigherDimensions.Polytopes.cell24.Proof.Certificate
#check @Nieuwland.HigherDimensions.cell24.Proof.isNopert_of_rootOK
#print axioms Nieuwland.HigherDimensions.cell24.Proof.isNopert_of_rootOK
#print axioms Nieuwland.HigherDimensions.cell24.Proof.step_sound
LEAN
lake env lean /tmp/Cell24Axioms.lean
```

shows that `isNopert_of_rootOK` turns `∀ j < chartData.atlasSize, RootOK polytope chartData j` (every box is
checked) into `polytope.IsNopert`, and that both theorems use only `[propext, Classical.choice, Quot.sound]`.

**The certificate's pieces.**

```sh
python3 scripts/certificates.py fetch cell24
```

downloads the asset (with `gh` if it is logged in, otherwise over HTTPS), checks every piece's size and SHA-256
against `manifest.json`, and only then puts the pieces into `Certificates/cell24/`. By hand: download the asset,
run `tar -xJf HigherDimensions.cell24.tar.xz` here, and check with `python3 scripts/certificates.py status cell24`.

**One chunk (about 12 minutes).** `lake build HigherDimensions.Certificates.cell24.Chunks.Chunk0133` builds the
checker's native code and the theorem of the last chunk, whose data are 1.6 MB.

**Everything (about 64 core-hours).**

```sh
lake build cell24Certificates
python3 scripts/cell24/audit.py Certificates/cell24/manifest.tsv Certificates/cell24 full data
```

The first command builds the checker's native code, the 134 chunk theorems, `All` (every box is checked), and
`Result`. The chunks took 64 core-hours on our machines (Google Cloud C2D), from 12 to 67 minutes each. Each
needs up to about 1 GB of memory, and Lake builds them in parallel. `All` and `Result` then take a few seconds
and 3.8 GB. The audit ends with `audit: ok: Nieuwland.HigherDimensions.cell24.isNopert: Lean's axioms
and 134 chunk axioms (roots 0..463039, 566181803 bytes), sources as generated, data as in the manifest`.

Checked in a fresh clone: `lake build` without the certificate, the quick route above, and the one chunk. The
certificate's modules and data, and the compiled checker's code, are byte for byte those of the build that was
audited. With the chunk built here and that build's other 133 compiled chunks in place, `All`, `Result`, and the
audit with data pass here too.
