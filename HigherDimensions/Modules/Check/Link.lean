import HigherDimensions.Modules.Check.Formula
import HigherDimensions.Modules.Check.Chain

/-!
# Links and trace increases from the pose's numerator and denominator

The checks bound polynomials in the numerator `N = phiNum m w` and the denominator
`D = phiDen m w` of the pose `Φ = phi m w = D⁻¹ N` (`Formula.phi_eq`), never `Φ` itself:

- `dot_phi_le`: a row `p ⬝ N v ≤ D E` (with `E ≥ 0`) gives `p ⬝ Φ v ≤ E`, also where `D = 0`
  (there `Φ = 0`);
- `link_point`: rows for every vertex of `P`, nonnegative weights `μ` summing to `E > 0`: the
  point `E⁻¹ Σ μ_k q_k` of the triangle between the facets `f` and `g` is a link of a chain;
- `trace_lt`: `tr (N g) - tr N > 0` gives `tr Φ < tr (Φ g)` (then `D > 0`).
-/

open Matrix

namespace Nieuwland.HigherDimensions.Check

namespace Formula

theorem phiDen_nonneg (m : Fin 4 → ℝ) (w : Fin 3 → ℝ) : 0 ≤ phiDen m w := by
  simp only [phiDen, one_real]
  apply mul_nonneg
  · nlinarith [mul_self_nonneg (m 0), mul_self_nonneg (m 1), mul_self_nonneg (m 2),
      mul_self_nonneg (m 3)]
  · nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem eq_zero_of_phiDen_eq_zero {m : Fin 4 → ℝ} {w : Fin 3 → ℝ} (h : phiDen m w = 0) :
    m = 0 := by
  by_contra hm
  exact (phiDen_pos hm w).ne' h

theorem phiNum_zero (w : Fin 3 → ℝ) (i j : Fin 4) : phiNum (0 : Fin 4 → ℝ) w i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [phiNum, phiNumOf, phiLeft, phiRight, qmul, mulConjBasis, onePlus, oneMinus]

/-- **A row of the numerator** gives the row of the pose. -/
theorem dot_phi_le {m : Fin 4 → ℝ} {w : Fin 3 → ℝ} {p v : Fin 4 → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (h : p ⬝ᵥ (Matrix.of (phiNum m w) *ᵥ v) ≤ phiDen m w * E) :
    p ⬝ᵥ (Pose.phi m w *ᵥ v) ≤ E := by
  rw [phi_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rcases (phiDen_nonneg m w).eq_or_lt with hD | hD
  · rw [← hD, _root_.inv_zero, zero_mul]
    exact hE
  · rw [inv_mul_le_iff₀ hD]
    exact h

/-- **A trace increase of the numerator** is one of the pose. -/
theorem trace_lt {m : Fin 4 → ℝ} {w : Fin 3 → ℝ} {g : Matrix (Fin 4) (Fin 4) ℝ}
    (h : 0 < (Matrix.of (phiNum m w) * g).trace - (Matrix.of (phiNum m w)).trace) :
    (Pose.phi m w).trace < (Pose.phi m w * g).trace := by
  have hD : 0 < phiDen m w := by
    rcases (phiDen_nonneg m w).eq_or_lt with hD | hD
    · exfalso
      have hm := eq_zero_of_phiDen_eq_zero hD.symm
      subst hm
      have h0 : Matrix.of (phiNum (0 : Fin 4 → ℝ) w) = 0 := by
        ext i j
        exact phiNum_zero w i j
      rw [h0] at h
      simp at h
    · exact hD
  rw [phi_eq, smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hD)

end Formula

/-- **A link from the rows**: nonnegative weights `μ` summing to `E > 0` and, for every vertex `p`
of `P`, `p ⬝ N v ≤ D E` with `v = Σ μ_k q_k` over the triangle between the facets `f` and `g`
give a point of a chain's link. -/
theorem link_point {P : Polytope 4} {B : BodyTables} (hB : B.ListsVertices P)
    (hq : B.qInPolar = true) {f g a b c : ℕ} (ht : B.triangleOf f g = some (a, b, c))
    (m : Fin 4 → ℝ) (w : Fin 3 → ℝ) (μ : Fin 3 → ℝ) (E : ℝ) (hμ : ∀ j, 0 ≤ μ j) (hE : 0 < E)
    (hsum : μ 0 + μ 1 + μ 2 = E)
    (hrow : ∀ k < B.p.size, B.pR k ⬝ᵥ (Matrix.of (Formula.phiNum m w) *ᵥ
      (μ 0 • B.qR a + μ 1 • B.qR b + μ 2 • B.qR c)) ≤ Formula.phiDen m w * E) :
    ∃ y, y ∈ P.polar ∧ Pose.phi m w *ᵥ y ∈ P.polar ∧ B.pR f ⬝ᵥ y = 1 ∧ B.pR g ⬝ᵥ y = 1 :=
  ⟨_, B.triangle_point hB hq ht μ E hμ hE hsum fun k hk => Formula.dot_phi_le hE.le (hrow k hk)⟩

end Nieuwland.HigherDimensions.Check
