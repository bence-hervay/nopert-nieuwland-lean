import HigherDimensions.Modules.Pose.NormalForm

/-!
# Example: one improper map in the mirror form

`Φ` turns the plane `(e₀, e₁)` by a quarter turn and reflects `e₃`. The steps of the normal form
(`Modules/Pose/NormalForm.lean`) that need no symmetry group, on this `Φ`:

1. `Φ` is orthogonal with `det Φ = -1` (`mem_orthogonalGroup`, `det_Φ`);
2. it reverses `m = e₃` (`Φ_mulVec_m`), the vector `exists_mulVec_eq_neg` finds;
3. its trace is `0 > -2`, so it is `phi m w` for some `w` (`exists_phi_eq`, here `exists_w`), and
   `tr ≥ 0` bounds `|wᵢ| ≤ 1` (`abs_le_one_of_trace_phi_nonneg`);
4. the Cayley vector is `w = (1, 0, 0)` (`phi_m_w`): `tr = 2 (1 - |w|²) / (1 + |w|²) = 0`.

`Polytopes/cell24/Proof/Pose/Examples.lean` continues with the 24-cell's chamber. Not imported by
any proof.
-/

open Matrix

namespace Nieuwland.HigherDimensions.Pose.Examples

/-- A quarter turn in the `(e₀, e₁)` plane, then the reflection in `e₃^⊥`. -/
def Φ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- The reversed vector `e₃`. -/
def m : Fin 4 → ℝ := ![0, 0, 0, 1]

theorem mem_orthogonalGroup : Φ ∈ orthogonalGroup (Fin 4) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Φ, mul_apply, Fin.sum_univ_four, one_apply]

theorem det_Φ : Φ.det = -1 := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Φ, Fin.succAbove]

theorem Φ_mulVec_m : Φ *ᵥ m = -m := by
  ext i
  fin_cases i <;> simp [Φ, m, mulVec, dotProduct, Fin.sum_univ_four]

theorem trace_Φ : Φ.trace = 0 := by
  simp [Φ, trace, Fin.sum_univ_four]

theorem m_ne_zero : m ≠ 0 := fun h => by simpa [m] using congrFun h 3

/-- Step 3, by the general theorem: `Φ = phi m w` for some `w`, with `|wᵢ| ≤ 1`. -/
theorem exists_w : ∃ w, Φ = phi m w ∧ ∀ i, |w i| ≤ 1 := by
  obtain ⟨w, hw⟩ := exists_phi_eq mem_orthogonalGroup det_Φ m_ne_zero Φ_mulVec_m
    (by rw [trace_Φ]; norm_num)
  exact ⟨w, hw, abs_le_one_of_trace_phi_nonneg m_ne_zero (by rw [← hw, trace_Φ])⟩

/-- Step 4, explicitly: the Cayley vector is `w = (1, 0, 0)`. -/
theorem phi_m_w : phi m ![1, 0, 0] = Φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phi, phiMap, m, Φ, toQuat, ofQuat, pureQuat, Quaternion.normSq_def', Pi.single_apply]

/-- `w ≠ 0`: `Φ` is not the reflection `phi m 0` in `m^⊥` (which has trace `2`). -/
example : Φ ≠ phi m 0 := fun h => by
  have := congrArg trace h
  rw [trace_Φ, trace_phi m_ne_zero] at this
  norm_num at this

end Nieuwland.HigherDimensions.Pose.Examples
