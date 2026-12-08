import HigherDimensions.Definitions.Rupertness
import HigherDimensions.Modules.Staircase
import HigherDimensions.Polytopes.CrossPolytope.Definition

/-!
# The cross-polytope is Rupert: the proof

The hole is the cross-polytope itself (`R₂ = 1`), the plug is turned by a rotation `R` under which
every axis looks short, and there is no move (`t = 0`).

The hole's shadow contains the open `ℓ₁` unit ball `U` of `ℝᵈ⁻¹`: a point `y` of `U` is the
shadow of `(y, 0)`, which has `ℓ₁` norm below `1` and so lies in the cross-polytope
(`mem_hull_of_l1_le_one`). The plug's vertices `±eₖ` have the shadows `±proj (R eₖ)`, of `ℓ₁` length
`screenLength R k`. So the plug fits through as soon as every axis has screen length below `1`
(`isRupert_of_screenLength_lt_one`, by `Polytope.fitsThrough_of_isOpen_of_convex`), and the
staircase rotations do that in every dimension (`exists_mem_SO_screenLength_lt_one`).
-/

open Matrix

namespace Nieuwland.HigherDimensions.CrossPolytope.Proof

/-- The vertices of the cross-polytope are the `±eᵢ`. -/
lemma mem_vertices {d : ℕ} {v : Fin d → ℝ} :
    v ∈ (polytope d).vertices ↔ ∃ i, v = Pi.single i 1 ∨ v = Pi.single i (-1) := by
  simp [polytope]

/-- **The closed `ℓ₁` unit ball lies in the cross-polytope** (`d ≥ 1`). -/
lemma mem_hull_of_l1_le_one {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ} (hx : l1 x ≤ 1) :
    x ∈ (polytope d).hull :=
  mem_convexHull_of_l1_le_one hd (fun i => ⟨mem_vertices.mpr ⟨i, .inl rfl⟩,
    mem_vertices.mpr ⟨i, .inr rfl⟩⟩) hx

/-- **The key fact for the cross-polytope**: it is Rupert if some rotation `R` gives every axis a
screen length below `1`. The plug is turned by `R`, the hole stays, and there is no move; the open
`ℓ₁` unit ball of the screen separates the two shadows. -/
theorem isRupert_of_screenLength_lt_one {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R ∈ SO(n + 1)) (hL : ∀ k, screenLength R k < 1) : (polytope (n + 1)).IsRupert := by
  refine Polytope.fitsThrough_of_isOpen_of_convex hR (one_mem _) 0 isOpen_l1_lt_one
    convex_l1_lt_one (fun v hv => ?_) (fun y (hy : l1 y < 1) => ?_)
  · -- the plug's vertices `±eₖ`
    obtain ⟨k, rfl | rfl⟩ := mem_vertices.mp hv <;>
    · change l1 (proj (R *ᵥ _) + 0) < 1
      rw [add_zero, l1_proj_mulVec_single]
      simpa using hL k
  · -- the open `ℓ₁` ball lies in the hole's shadow: `y` is the shadow of `(y, 0)`
    exact ⟨lift n y, mem_hull_of_l1_le_one (by omega) (by simpa using hy.le), by simp⟩

/-- The `d`-dimensional cross-polytope is Rupert for every `d ≥ 2`. -/
theorem isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨R, hR, hL⟩ := exists_mem_SO_screenLength_lt_one n
  exact isRupert_of_screenLength_lt_one hR hL

end Nieuwland.HigherDimensions.CrossPolytope.Proof
