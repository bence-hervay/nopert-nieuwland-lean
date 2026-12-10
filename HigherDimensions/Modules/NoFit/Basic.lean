import HigherDimensions.Definitions.Rupertness

/-!
# No fit: the objects of the criterion, for any polytope in `ℝᵈ`

For a polytope `P` (in the proofs: centrally symmetric, with `0` in its interior) and a matrix `Φ`
(in the proofs: orthogonal):

- `P.polar`: the points `x` with `p ⬝ᵥ x ≤ 1` for every vertex `p` of `P`; its facets are
  `{x ∈ P.polar | p ⬝ᵥ x = 1}`, one per vertex `p`;
- `P.FitsWith Φ`: the plug `Φ P` fits through the hole `P` along some view, after some translation
  (a fit of `P` through itself with rotations `R₁, R₂` is `P.FitsWith (R₂ᵀ R₁)`);
- `P.HasAntipodalChain Φ`: points `y₀, …, y_k` of the polar with `Φ yᵢ` in the polar, each two
  consecutive ones (and `y_k`, `-y₀`) on a common facet: a path from `y₀` to `-y₀` in
  `{x | h(Φ x) ≤ h(x)}`, which meets every view's screen and so excludes every fit
  (`Modules/NoFit`);
- `P.IsSymmetry g`: `g` is orthogonal and maps the vertices of `P` to vertices of `P`;
- `IsReflection Φ`: `Φ` is the reflection in a hyperplane `m^⊥`.
-/

namespace Nieuwland.HigherDimensions

open Matrix

variable {d : ℕ}

/-- The **polar** of `P`: the points `x` with `p ⬝ᵥ x ≤ 1` for every vertex `p` of `P`. -/
def Polytope.polar (P : Polytope d) : Set (Fin d → ℝ) :=
  {x | ∀ p ∈ P.vertices, p ⬝ᵥ x ≤ 1}

/-- `Φ` **fits** for `P`: for some view (a rotation `R`, the shadow `proj ∘ R`) and some translation
`t`, the shadow of the plug `Φ P`, moved by `t`, lies in the interior of the shadow of the hole
`P`. -/
def Polytope.FitsWith (P : Polytope d) (Φ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ R ∈ SO(d), ∃ t : Fin (d - 1) → ℝ,
    {proj (R *ᵥ (Φ *ᵥ x)) + t | x ∈ P.hull} ⊆ interior {proj (R *ᵥ x) | x ∈ P.hull}

/-- An **antipodal chain** for `Φ`: points `y₀, …, y_k` of the polar with `Φ yᵢ` in the polar, such
that each two consecutive points lie on a common facet of the polar, and so do `y_k` and `-y₀`.
-/
def Polytope.HasAntipodalChain (P : Polytope d) (Φ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (k : ℕ) (y : Fin (k + 1) → Fin d → ℝ),
    (∀ i, y i ∈ P.polar ∧ Φ *ᵥ y i ∈ P.polar) ∧
    (∀ i : Fin k, ∃ p ∈ P.vertices, p ⬝ᵥ y i.castSucc = 1 ∧ p ⬝ᵥ y i.succ = 1) ∧
    (∃ p ∈ P.vertices, p ⬝ᵥ y (Fin.last k) = 1 ∧ p ⬝ᵥ (-y 0) = 1)

/-- A **symmetry** of `P`: an orthogonal map that sends every vertex of `P` to a vertex of `P`. -/
def Polytope.IsSymmetry (P : Polytope d) (g : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  g ∈ orthogonalGroup (Fin d) ℝ ∧ ∀ p ∈ P.vertices, g *ᵥ p ∈ P.vertices

/-- `Φ` is the **reflection** in the hyperplane `m^⊥`: `Φ = 1 - (2 / |m|²) m mᵀ` for some `m ≠ 0`.
-/
def IsReflection (Φ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ m : Fin d → ℝ, m ≠ 0 ∧ Φ = 1 - (2 / (m ⬝ᵥ m)) • vecMulVec m m

end Nieuwland.HigherDimensions
