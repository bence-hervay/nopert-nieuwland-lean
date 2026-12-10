import HigherDimensions.Modules.NoFit.CentralSymmetry

/-!
# From a fit to an improper relative map

A fit `(R₁, R₂, t)` of a polytope `P` through itself gives `P.FitsWith (R₂ᵀ R₁)`: the view `R₂` sees
the plug `R₂ᵀ R₁ P` as `R₁` sees `P` (`Polytope.fitsWith_transpose_mul`). A symmetry `r` of `P`
maps the hull into itself, so the shadow of `Φ r P` lies in that of `Φ P`, and `P.FitsWith Φ`
gives `P.FitsWith (Φ r)` (`Polytope.fitsWith_mul_of_isSymmetry`). With an improper symmetry `r`
(`det r = -1`, e.g. a reflection of `P`), the relative map becomes improper: if no improper
orthogonal `Φ` fits, `P` is a Nopert (`Polytope.isNopert_of_forall_improper`).
-/

open Matrix

namespace Nieuwland.HigherDimensions

variable {d : ℕ}

/-- The transpose of an orthogonal matrix is orthogonal. -/
theorem transpose_mem_orthogonalGroup {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ orthogonalGroup (Fin d) ℝ) : Rᵀ ∈ orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_transpose]
  exact (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR

namespace Polytope

variable {P : Polytope d}

/-- **A symmetry can be put in front of the plug.** A symmetry `r` maps the hull of `P` into
itself, so the shadow of `Φ r P` lies in that of `Φ P`. (Only `r`'s action on the vertices is
used.) -/
theorem fitsWith_mul_of_isSymmetry {Φ r : Matrix (Fin d) (Fin d) ℝ} (hr : P.IsSymmetry r)
    (h : P.FitsWith Φ) : P.FitsWith (Φ * r) := by
  obtain ⟨R, hR, t, hfit⟩ := h
  refine ⟨R, hR, t, subset_trans ?_ hfit⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨r *ᵥ x, P.mulVec_mem_hull hr.2 hx, by simp only [mulVec_mulVec]⟩

/-- A fit of `P` through itself with rotations `R₁, R₂` is `P.FitsWith (R₂ᵀ R₁)`. -/
theorem fitsWith_transpose_mul {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ} (hR₂ : R₂ ∈ SO(d))
    {t : Fin (d - 1) → ℝ}
    (h : {proj (R₁ *ᵥ x) + t | x ∈ P.hull} ⊆ interior {proj (R₂ *ᵥ x) | x ∈ P.hull}) :
    P.FitsWith (R₂ᵀ * R₁) := by
  have hR₂' : R₂ * R₂ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin d) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hR₂).1
  refine ⟨R₂, hR₂, t, fun y ⟨x, hx, hy⟩ => h ⟨x, hx, ?_⟩⟩
  rw [← hy, mulVec_mulVec, ← Matrix.mul_assoc, hR₂', Matrix.one_mul]

/-- **Reduction to improper relative maps.** If `P` has an improper symmetry `r` and no improper
orthogonal `Φ` fits, `P` is a Nopert: a fit with rotations `R₁, R₂` gives the improper
`R₂ᵀ R₁ r` that fits. -/
theorem isNopert_of_forall_improper {r : Matrix (Fin d) (Fin d) ℝ} (hr : P.IsSymmetry r)
    (hdet : r.det = -1)
    (h : ∀ Φ ∈ orthogonalGroup (Fin d) ℝ, Φ.det = -1 → ¬ P.FitsWith Φ) :
    P.IsNopert := by
  rintro ⟨R₁, hR₁, R₂, hR₂, t, hfit⟩
  have hR₁' := mem_specialOrthogonalGroup_iff.mp hR₁
  have hR₂' := mem_specialOrthogonalGroup_iff.mp hR₂
  refine h (R₂ᵀ * R₁ * r) ?_ ?_ (fitsWith_mul_of_isSymmetry hr (fitsWith_transpose_mul hR₂ hfit))
  · exact mul_mem (mul_mem (transpose_mem_orthogonalGroup hR₂'.1) hR₁'.1) hr.1
  · rw [det_mul, det_mul, det_transpose, hR₁'.2, hR₂'.2, hdet]
    norm_num

end Polytope

/-! ## Example -/

/-- `-1` is a symmetry of every centrally symmetric body. -/
example (P : Polytope d) (hP : P.IsCentrallySymmetric) : P.IsSymmetry (-1) :=
  ⟨by simp [mem_orthogonalGroup_iff], fun p hp => by rw [neg_mulVec, one_mulVec]; exact hP p hp⟩

end Nieuwland.HigherDimensions
