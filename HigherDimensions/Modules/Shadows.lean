import HigherDimensions.Definitions.Rupertness
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Shadows, and a criterion for fitting through

The shadow of a polytope turned by `R` and moved by `t` is the image of its points under
`x ↦ proj (R x) + t`, an affine map. So the shadow of a convex hull is the convex hull of the
shadows of its points (`shadow_convexHull`), and only vertices need checking for the plug: if an
open convex set `U` lies in the hole's shadow and contains the shadows of the plug's vertices, the
plug fits through (`Polytope.fitsThrough_of_isOpen_of_convex`).

`lift n` is the screen `ℝⁿ` put back into `ℝⁿ⁺¹` as the hyperplane `xₙ = 0`, a right inverse of
`proj` (`proj_lift`).
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {d : ℕ}

/-- `proj` as a linear map `ℝᵈ → ℝᵈ⁻¹`. -/
def projₗ (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d - 1) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Fin.castLE (Nat.sub_le d 1))

@[simp]
lemma projₗ_apply (p : Fin d → ℝ) : projₗ d p = proj p := rfl

lemma proj_neg (p : Fin d → ℝ) : proj (-p) = -proj p := map_neg (projₗ d) p

/-- The shadow map of the polytopes turned by `R` and moved by `t`: `x ↦ proj (R x) + t`, an
affine map. -/
def shadowMap (R : Matrix (Fin d) (Fin d) ℝ) (t : Fin (d - 1) → ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin (d - 1) → ℝ) :=
  ((projₗ d).comp R.mulVecLin).toAffineMap + AffineMap.const ℝ (Fin d → ℝ) t

@[simp]
lemma shadowMap_apply (R : Matrix (Fin d) (Fin d) ℝ) (t : Fin (d - 1) → ℝ) (x : Fin d → ℝ) :
    shadowMap R t x = proj (R *ᵥ x) + t := rfl

/-- **The shadow of a convex hull is the convex hull of the shadows** of its points, for every
turn `R` and move `t`: `x ↦ proj (R x) + t` is affine. -/
theorem shadow_convexHull (R : Matrix (Fin d) (Fin d) ℝ) (t : Fin (d - 1) → ℝ)
    (s : Set (Fin d → ℝ)) :
    {proj (R *ᵥ x) + t | x ∈ convexHull ℝ s} = convexHull ℝ {proj (R *ᵥ x) + t | x ∈ s} :=
  (shadowMap R t).image_convexHull s

/-- **A criterion for fitting through.** `plug` fits through `hole` if, for some rotations `R₁`,
`R₂` and a move `t`, an open convex set `U` contains the shadows `proj (R₁ v) + t` of the plug's
vertices and lies in the shadow of `R₂ hole`. The plug's shadow is the convex hull of its vertices'
shadows (`shadow_convexHull`), so it lies in the convex `U`; the open `U` lies in the interior of
the hole's shadow. -/
theorem Polytope.fitsThrough_of_isOpen_of_convex {plug hole : Polytope d}
    {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ} (hR₁ : R₁ ∈ SO(d)) (hR₂ : R₂ ∈ SO(d))
    (t : Fin (d - 1) → ℝ) {U : Set (Fin (d - 1) → ℝ)} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hplug : ∀ v ∈ plug.vertices, proj (R₁ *ᵥ v) + t ∈ U)
    (hhole : U ⊆ {proj (R₂ *ᵥ x) | x ∈ hole.hull}) :
    plug.FitsThrough hole := by
  refine ⟨R₁, hR₁, R₂, hR₂, t, ?_⟩
  rw [Polytope.hull, shadow_convexHull]
  refine (convexHull_min ?_ hUc).trans (interior_maximal hhole hUo)
  rintro _ ⟨v, hv, rfl⟩
  exact hplug v hv

/-- The screen `ℝⁿ` as the hyperplane `xₙ = 0` of `ℝⁿ⁺¹`: `y ↦ (y, 0)`. A right inverse of
`proj` (`proj_lift`). -/
def lift (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y := Fin.snoc y 0
  map_add' y z := by
    ext j
    induction j using Fin.lastCases <;> simp
  map_smul' a y := by
    ext j
    induction j using Fin.lastCases <;> simp

@[simp]
lemma lift_castSucc {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : lift n y i.castSucc = y i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) ..

@[simp]
lemma lift_last {n : ℕ} (y : Fin n → ℝ) : lift n y (Fin.last n) = 0 :=
  Fin.snoc_last (α := fun _ => ℝ) ..

/-- In `ℝⁿ⁺¹`, `proj` reads the coordinates `0, …, n - 1`. -/
lemma proj_apply_castSucc {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) : proj p i = p i.castSucc :=
  rfl

/-- The shadow of the lifted `y` is `y`. -/
@[simp]
lemma proj_lift {n : ℕ} (y : Fin n → ℝ) : proj (lift n y) = y :=
  funext fun i => lift_castSucc y i

end Nieuwland.HigherDimensions
