import HigherDimensions.Polytopes.cell24.Proof.Pose.Symmetry
import HigherDimensions.Polytopes.cell24.Proof.Pose.Walls

/-!
# The symmetry normal form of an improper map (owner: pose)

notes/cell24/solver-plan.md sections 2 and 4b. Every improper orthogonal `Φ` becomes, after
multiplying by symmetries on both sides, `g Φ g' = phi m w` with

- `m = (1, a, b, c)` in the closed `chamber`, `a + b + c ≤ 1`, `a ≥ b ≥ c ≥ 0` (the cone over the
  rays `n = (1, 0, 0, 0)`, `p = (1, 1, 0, 0)`, `e = (2, 1, 1, 0)`, `t = (3, 1, 1, 1)`);
- `|w|∞ ≤ 1`;
- `phi m w` trace-maximal: `tr (phi m w * g'') ≤ tr (phi m w)` for every proper symmetry `g''`.

The polar chart's coordinates are `(a, b, c) = (m 1, m 2, m 3)` and `s = |w|∞`. When `w = 0`,
`phi m w` is the reflection in `m^⊥` (`isReflection_phi_zero`), and then `Φ r` is a reflection for
the symmetry `r = g' g` (`isReflection_mul_of_isReflection_mul_mul`).

The proof is the general one for a group with a chamber (`Pose.ChamberGroup.exists_normalForm` in
`Modules/Pose/NormalForm.lean`), for the symmetries of `P` with the chamber's walls
(`Pose/Walls.lean`), then `m` rescaled to `m 0 = 1`. The steps: the proper symmetries `±1` give a
proper `g` with `tr (Φ g) ≥ 0`, and a trace-maximal one (finitely many symmetries);
`det (Φ + 1) = 0` gives the `(-1)`-eigenvector `m`; a symmetry `h` maximising `⟨h m, ρ⟩` puts `m`
in the chamber (else a wall reflection would increase it), and conjugating by `h` keeps
trace-maximality; the Cayley vector `w` of the rotation about `m` has
`tr Φ = 2 (1 - |w|²) / (1 + |w|²) ≥ 0`, so `|w| ≤ 1`.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Matrix

/-- `Φ` is **trace-maximal**: no proper symmetry `g` has `tr (Φ g) > tr Φ`. -/
def IsTraceMaximal (Φ : M4) : Prop :=
  ∀ g : M4, IsSymmetry g → g.det = 1 → (Φ * g).trace ≤ Φ.trace

/-- **The normal form.** Every improper orthogonal `Φ` has symmetries `g, g'` with
`g Φ g' = phi m w`, `m = (1, a, b, c)` in the chamber, `|w|∞ ≤ 1` and `phi m w` trace-maximal. -/
theorem exists_normalForm {Φ : M4} (hΦ : Φ ∈ orthogonalGroup (Fin 4) ℝ) (hdet : Φ.det = -1) :
    ∃ g g' : M4, IsSymmetry g ∧ IsSymmetry g' ∧ ∃ (m : V4) (w : Fin 3 → ℝ),
      g * Φ * g' = phi m w ∧ m 0 = 1 ∧ m ∈ chamber ∧ (∀ i, |w i| ≤ 1) ∧
        IsTraceMaximal (phi m w) := by
  obtain ⟨g, hg, g', hg', m, w, e, hm, hch, hw, ht⟩ := chamberGroup.exists_normalForm hΦ hdet
  rw [chamberGroup_chamber] at hch
  have h0 : 0 < m 0 := pos_zero_of_mem_chamber hch hm
  refine ⟨g, g', hg, hg', (m 0)⁻¹ • m, w, ?_, by simp [h0.ne'],
    smul_mem_chamber (by positivity) hch, hw, ?_⟩
  · rw [Pose.phi_smul_left (inv_ne_zero h0.ne'), e]
  · rw [Pose.phi_smul_left (inv_ne_zero h0.ne')]
    exact fun k hk hk1 => ht k hk hk1

/-- At `w = 0`, `phi m w` is the reflection in `m^⊥`. -/
theorem isReflection_phi_zero {m : V4} (hm : m ≠ 0) : IsReflection (phi m 0) :=
  Pose.isReflection_phi_zero hm

/-- If `g Φ g'` is a reflection, with `g, g'` symmetries, then so is `Φ r` for the symmetry
`r = g' g` (it is `gᵀ (g Φ g') g`). -/
theorem isReflection_mul_of_isReflection_mul_mul {Φ g g' : M4} (hg : IsSymmetry g)
    (hg' : IsSymmetry g') (h : IsReflection (g * Φ * g')) :
    IsSymmetry (g' * g) ∧ IsReflection (Φ * (g' * g)) :=
  ⟨Polytope.IsSymmetry.mul hg' hg, Pose.isReflection_mul_of_isReflection_mul_mul hg.1 h⟩

end Nieuwland.HigherDimensions.cell24.Proof
