import HigherDimensions.Modules.Pose.Conjugation
import HigherDimensions.Modules.NoFit.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Real.Sqrt

/-!
# Improper orthogonal maps of `ℝ⁴` in the mirror form

Every improper orthogonal map `Φ` of `ℝ⁴` reverses some vector `m` (`exists_mulVec_eq_neg`), and
when its rotation part turns by less than a half turn (`tr Φ > -2`) it is `phi m w`: the reflection
in `m^⊥` followed by the rotation about `m` with Cayley vector `w` (`exists_phi_eq`). Facts about
`phi m w` (`m ≠ 0`):

- `phi_smul_left`: it depends on the line of `m` only;
- `trace_phi`: `tr (phi m w) = 2 (1 - |w|²) / (1 + |w|²)`, so `tr ≥ 0` gives `|wᵢ| ≤ 1`
  (`abs_le_one_of_trace_phi_nonneg`);
- `phi_zero`, `isReflection_phi_zero`: at `w = 0` it is the reflection in `m^⊥`.

The proof of `exists_phi_eq` turns `Φ` into the rotation `c(y) = -Φ(ȳ m) m̄` of `ℍ` (`|m| = 1`),
which fixes `1` and so is the conjugation by its axis quaternion `q` (`toQuat_mulVec_mul_axis`);
then `Φ x = -q m x̄ q⁻¹ m`, `q.re = tr Φ + 2 > 0`, and `w = (q.imI, q.imJ, q.imK) / q.re`.
-/

open Matrix

namespace Nieuwland.HigherDimensions.Pose

/-! ## The reversed vector -/

/-- An improper orthogonal map reverses some vector: `det (Φ + 1) = det Φ det (1 + Φᵀ) =
-det (Φ + 1)`. -/
theorem exists_mulVec_eq_neg {n : Type*} [Fintype n] [DecidableEq n] {Φ : Matrix n n ℝ}
    (hΦ : Φ ∈ orthogonalGroup n ℝ) (hdet : Φ.det = -1) : ∃ m ≠ 0, Φ *ᵥ m = -m := by
  have h1 : Φ + 1 = Φ * (1 + Φ)ᵀ := by
    rw [transpose_add, transpose_one, mul_add, mul_one, (mem_orthogonalGroup_iff _ _).mp hΦ]
  have h0 : (Φ + 1).det = 0 := by
    have h := congrArg det h1
    rw [det_mul, det_transpose, hdet, add_comm 1 Φ] at h
    linarith
  obtain ⟨m, hm, h⟩ := exists_mulVec_eq_zero_iff.mpr h0
  refine ⟨m, hm, ?_⟩
  rw [add_mulVec, one_mulVec] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ## Coordinates of quaternions -/

@[simp] theorem toQuat_neg (x : Fin 4 → ℝ) : toQuat (-x) = -toQuat x := rfl

@[simp] theorem toQuat_add (x y : Fin 4 → ℝ) : toQuat (x + y) = toQuat x + toQuat y := rfl

@[simp] theorem toQuat_smul (t : ℝ) (x : Fin 4 → ℝ) : toQuat (t • x) = t • toQuat x := rfl

@[simp] theorem ofQuat_neg (q : Quaternion ℝ) : ofQuat (-q) = -ofQuat q := by
  ext i; fin_cases i <;> rfl

@[simp] theorem ofQuat_smul (t : ℝ) (q : Quaternion ℝ) : ofQuat (t • q) = t • ofQuat q := by
  ext i; fin_cases i <;> rfl

@[simp] theorem toQuat_single_zero : toQuat (Pi.single 0 1) = 1 := by
  ext <;> simp [toQuat]

theorem rmulMatrix_mulVec (a : Quaternion ℝ) (x : Fin 4 → ℝ) :
    rmulMatrix a *ᵥ x = ofQuat (toQuat x * a) :=
  toQuat_injective (by rw [toQuat_rmulMatrix_mulVec, toQuat_ofQuat])

theorem conjMatrix_mulVec (x : Fin 4 → ℝ) : conjMatrix *ᵥ x = ofQuat (star (toQuat x)) :=
  toQuat_injective (by rw [toQuat_conjMatrix_mulVec, toQuat_ofQuat])

theorem dotProduct_self_eq_normSq (m : Fin 4 → ℝ) : m ⬝ᵥ m = Quaternion.normSq (toQuat m) := by
  simp [dotProduct, Fin.sum_univ_four, Quaternion.normSq_def', sq]

/-- `y ↦ m ȳ m` is `y ↦ 2 ⟨m, y⟩ m - |m|² y`. -/
theorem rmulMatrix_mul_conjMatrix_mul_rmulMatrix_star (m : Fin 4 → ℝ) :
    rmulMatrix (toQuat m) * conjMatrix * rmulMatrix (star (toQuat m)) =
      (2 : ℝ) • vecMulVec m m - Quaternion.normSq (toQuat m) • 1 := by
  rw [Quaternion.normSq_def']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rmulMatrix, conjMatrix, toQuat, mul_apply, Fin.sum_univ_four, vecMulVec_apply,
      one_apply] <;> ring

/-! ## Facts about `phi m w` -/

theorem normSq_toQuat_ne_zero {m : Fin 4 → ℝ} (hm : m ≠ 0) : Quaternion.normSq (toQuat m) ≠ 0 :=
  Quaternion.normSq_ne_zero.mpr fun h => hm (by
    rw [← ofQuat_toQuat m, h]; ext i; fin_cases i <;> rfl)

theorem normSq_pureQuat (w : Fin 3 → ℝ) : Quaternion.normSq (pureQuat w) = w ⬝ᵥ w := by
  simp [pureQuat, Quaternion.normSq_def', dotProduct, Fin.sum_univ_three, sq]

/-- `phi m w` depends on the line of `m` only. -/
theorem phiMap_smul_left {t : ℝ} (ht : t ≠ 0) (m : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    phiMap (t • m) w = phiMap m w := by
  funext x
  simp only [phiMap, toQuat_smul, Quaternion.normSq_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, ofQuat_neg, ofQuat_smul, smul_neg]
  congr 2
  rw [mul_assoc, mul_inv, mul_inv, ← mul_assoc]
  field_simp

theorem phi_smul_left {t : ℝ} (ht : t ≠ 0) (m : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    phi (t • m) w = phi m w := by
  simp only [phi, phiMap_smul_left ht]

/-- The trace of `phi m w` is `2 (1 - |w|²) / (1 + |w|²)`: the rotation part turns by
`θ = 2 atan |w|` (`tr = 2 cos θ`). -/
theorem trace_phi {m : Fin 4 → ℝ} (hm : m ≠ 0) (w : Fin 3 → ℝ) :
    (phi m w).trace = 2 * (1 - w ⬝ᵥ w) / (1 + w ⬝ᵥ w) := by
  have h := normSq_toQuat_ne_zero hm
  have hw : 0 ≤ w ⬝ᵥ w := by rw [← normSq_pureQuat]; exact Quaternion.normSq_nonneg
  have hw' : 1 + w ⬝ᵥ w ≠ 0 := by positivity
  simp only [trace, diag, phi, of_apply, Fin.sum_univ_four, phiMap, normSq_pureQuat]
  generalize hN : Quaternion.normSq (toQuat m) = N at h
  generalize hW : w ⬝ᵥ w = W at hw'
  simp [ofQuat, toQuat, pureQuat]
  field_simp
  rw [← hN, ← hW, Quaternion.normSq_def']
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- A trace `≥ 0` bounds the Cayley vector: `|wᵢ| ≤ 1`. -/
theorem abs_le_one_of_trace_phi_nonneg {m : Fin 4 → ℝ} (hm : m ≠ 0) {w : Fin 3 → ℝ}
    (htr : 0 ≤ (phi m w).trace) (i : Fin 3) : |w i| ≤ 1 := by
  rw [trace_phi hm] at htr
  have hw : 0 ≤ w ⬝ᵥ w := by rw [← normSq_pureQuat]; exact Quaternion.normSq_nonneg
  have h1 : w ⬝ᵥ w ≤ 1 := by
    by_contra h
    have : 2 * (1 - w ⬝ᵥ w) / (1 + w ⬝ᵥ w) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  have h2 : w i ^ 2 ≤ w ⬝ᵥ w := by
    simp only [dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  rw [abs_le]
  constructor <;> nlinarith


/-- At `w = 0`, `phi m w` is the reflection in `m^⊥`. -/
theorem phi_zero {m : Fin 4 → ℝ} (hm : m ≠ 0) :
    phi m 0 = 1 - (2 / (m ⬝ᵥ m)) • vecMulVec m m := by
  have h := normSq_toQuat_ne_zero hm
  have hW : Quaternion.normSq (pureQuat 0) = 0 := by simp [pureQuat, Quaternion.normSq_def']
  rw [dotProduct_self_eq_normSq]
  ext i j
  simp only [phi, phiMap, of_apply, hW, add_zero, mul_one]
  generalize hN : Quaternion.normSq (toQuat m) = N at h
  fin_cases i <;> fin_cases j <;>
    simp [ofQuat, toQuat, pureQuat, vecMulVec_apply, one_apply] <;>
    field_simp <;> (try (rw [← hN, Quaternion.normSq_def']; simp only [toQuat])) <;> ring

/-- Example: for `m = (1, 1, 0, 0)`, `phi m 0` is the reflection in `m^⊥`,
`x ↦ (-x₁, -x₀, x₂, x₃)`. -/
example : phi ![1, 1, 0, 0] 0 = !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  rw [phi_zero (by simp [funext_iff, Fin.forall_fin_succ])]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply, dotProduct, Fin.sum_univ_four]

/-- Example: `phi e₀ (1, 0, 0)` is `-1` on `e₀`, the identity on `e₁` and a quarter turn of
`(e₂, e₃)`; its trace is `2 (1 - |w|²) / (1 + |w|²) = 0`. -/
example : phi ![1, 0, 0, 0] ![1, 0, 0] = !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phi, phiMap, toQuat, ofQuat, pureQuat, Quaternion.normSq_def', Pi.single_apply]

example : (phi ![1, 0, 0, 0] ![1, 0, 0]).trace = 0 := by
  rw [trace_phi (by simp [funext_iff, Fin.forall_fin_succ])]
  norm_num [dotProduct, Fin.sum_univ_three]

theorem isReflection_phi_zero {m : Fin 4 → ℝ} (hm : m ≠ 0) : IsReflection (phi m 0) :=
  ⟨m, hm, phi_zero hm⟩

/-! ## Every improper map is `phi m w` -/

/-- **The mirror form**, for a unit vector `m` that `Φ` reverses. The rotation
`c(y) = -Φ(ȳ m) m̄` of `ℍ` fixes `1`, so it is the conjugation by its axis quaternion `q`
(`toQuat_mulVec_mul_axis`): `Φ x = -q m x̄ q⁻¹ m`, with `q.re = tr Φ + 2 > 0`.

Proof steps:
* The rotation `c(y) = -Φ(ȳ m) m̄`
* `q.re = tr c = tr Φ + 2`
* `Φ x = -q m x̄ q⁻¹ m`
* The Cayley vector `w = (q.imI, q.imJ, q.imK) / q.re`: `1 + w = q / q.re` -/
theorem exists_phi_eq_of_normSq_eq_one {Φ : Matrix (Fin 4) (Fin 4) ℝ} {m : Fin 4 → ℝ}
    (hΦ : Φ ∈ orthogonalGroup (Fin 4) ℝ) (hdet : Φ.det = -1)
    (hm : Quaternion.normSq (toQuat m) = 1) (hΦm : Φ *ᵥ m = -m) (htr : -2 < Φ.trace) :
    ∃ w, Φ = phi m w := by
  have hm' : Quaternion.normSq (star (toQuat m)) = 1 := by rw [Quaternion.normSq_star, hm]
  have hMM : star (toQuat m) * toQuat m = 1 := by
    rw [Quaternion.star_mul_self, hm, Quaternion.coe_one]
  have hMM' : toQuat m * star (toQuat m) = 1 := by
    rw [Quaternion.self_mul_star, hm, Quaternion.coe_one]
  set c := -(rmulMatrix (star (toQuat m)) * Φ * rmulMatrix (toQuat m) * conjMatrix) with hc
  have hact : ∀ v, toQuat (c *ᵥ v) =
      -(toQuat (Φ *ᵥ ofQuat (star (toQuat v) * toQuat m)) * star (toQuat m)) := by
    intro v
    simp only [hc, neg_mulVec, ← mulVec_mulVec, toQuat_neg, conjMatrix_mulVec, rmulMatrix_mulVec,
      toQuat_ofQuat]
  have hcO : c ∈ orthogonalGroup (Fin 4) ℝ := by
    have h := mul_mem (mul_mem (mul_mem (rmulMatrix_mem_orthogonalGroup hm') hΦ)
      (rmulMatrix_mem_orthogonalGroup hm)) conjMatrix_mem_orthogonalGroup
    rw [mem_orthogonalGroup_iff] at h ⊢
    rw [hc, transpose_neg, neg_mul_neg, h]
  have hcdet : c.det = 1 := by
    rw [hc, det_neg, det_mul, det_mul, det_mul, det_rmulMatrix, det_rmulMatrix, hdet,
      det_conjMatrix, hm', hm]
    norm_num
  have hc1 : c *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    apply toQuat_injective
    rw [hact, toQuat_single_zero, star_one, one_mul, ofQuat_toQuat, hΦm, toQuat_neg, neg_mul,
      neg_neg, hMM']
  have key := toQuat_mulVec_mul_axis hcO hcdet hc1
  have hqre : (axis c).re = Φ.trace + 2 := by
    change c.trace = Φ.trace + 2
    rw [hc, trace_neg, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      rmulMatrix_mul_conjMatrix_mul_rmulMatrix_star, hm, one_smul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, mul_vecMulVec, trace_vecMulVec,
      hΦm, neg_dotProduct, dotProduct_self_eq_normSq, hm, smul_eq_mul]
    ring
  set q := axis c with hq
  have hr : q.re ≠ 0 := by rw [hqre]; linarith
  have hq0 : q ≠ 0 := fun h => hr (by rw [h]; rfl)
  have hΦx : ∀ x, toQuat (Φ *ᵥ x) =
      -(q * toQuat m * star (toQuat x) * q⁻¹ * toQuat m) := by
    intro x
    have e : star (toQuat m * star (toQuat x)) * toQuat m = toQuat x := by
      rw [star_mul, star_star, mul_assoc, hMM, mul_one]
    have h1 := key (ofQuat (toQuat m * star (toQuat x)))
    rw [hact, toQuat_ofQuat, e, ofQuat_toQuat] at h1
    have h2 := (eq_mul_inv_iff_mul_eq₀ hq0).mpr h1
    calc toQuat (Φ *ᵥ x) = -(-(toQuat (Φ *ᵥ x) * star (toQuat m))) * toQuat m := by
          rw [neg_neg, mul_assoc, hMM, mul_one]
      _ = -(q * toQuat m * star (toQuat x) * q⁻¹ * toQuat m) := by
          rw [h2]; simp only [mul_assoc, neg_mul]
  refine ⟨![q.imI / q.re, q.imJ / q.re, q.imK / q.re], ?_⟩
  have hN : Quaternion.normSq q ≠ 0 := Quaternion.normSq_ne_zero.mpr hq0
  have hnW : 1 + Quaternion.normSq (pureQuat ![q.imI / q.re, q.imJ / q.re, q.imK / q.re]) =
      Quaternion.normSq q / q.re ^ 2 := by
    rw [Quaternion.normSq_def', Quaternion.normSq_def']
    simp [pureQuat]
    field_simp
    ring
  have hx : ∀ x, Φ *ᵥ x = phiMap m ![q.imI / q.re, q.imJ / q.re, q.imK / q.re] x := by
    intro x
    apply toQuat_injective
    rw [hΦx, phiMap, hm, one_mul, hnW, toQuat_smul, toQuat_ofQuat, Quaternion.inv_def]
    generalize Quaternion.normSq q = N at hN ⊢
    ext <;> simp [pureQuat] <;> field_simp
  ext i j
  have := congrFun (hx (Pi.single j 1)) i
  simpa [phi, mulVec, dotProduct, Pi.single_apply] using this

/-- **The mirror form.** An improper orthogonal map `Φ` of `ℝ⁴` that reverses `m ≠ 0` and turns by
less than a half turn (`tr Φ > -2`) is `phi m w`, for its Cayley vector `w`. -/
theorem exists_phi_eq {Φ : Matrix (Fin 4) (Fin 4) ℝ} {m : Fin 4 → ℝ}
    (hΦ : Φ ∈ orthogonalGroup (Fin 4) ℝ) (hdet : Φ.det = -1) (hm : m ≠ 0) (hΦm : Φ *ᵥ m = -m)
    (htr : -2 < Φ.trace) : ∃ w, Φ = phi m w := by
  have hN := normSq_toQuat_ne_zero hm
  have hN' : 0 < Quaternion.normSq (toQuat m) := lt_of_le_of_ne Quaternion.normSq_nonneg hN.symm
  set t := (Real.sqrt (Quaternion.normSq (toQuat m)))⁻¹ with ht
  have ht0 : t ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hN')
  have h1 : Quaternion.normSq (toQuat (t • m)) = 1 := by
    rw [toQuat_smul, Quaternion.normSq_smul, ht, inv_pow, Real.sq_sqrt hN'.le, inv_mul_cancel₀ hN]
  obtain ⟨w, hw⟩ := exists_phi_eq_of_normSq_eq_one hΦ hdet h1
    (by rw [mulVec_smul, hΦm, smul_neg]) htr
  exact ⟨w, by rw [hw, phi_smul_left ht0]⟩

end Nieuwland.HigherDimensions.Pose
