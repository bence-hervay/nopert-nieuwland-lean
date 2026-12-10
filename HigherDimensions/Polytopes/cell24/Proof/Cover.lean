import HigherDimensions.Modules.Charts.Cover
import HigherDimensions.Polytopes.cell24.Code.Charts
import HigherDimensions.Polytopes.cell24.Proof.Pose.NormalForm

/-!
# Every improper map without a reflection among its symmetry multiples has an antipodal chain

The symmetry normal form (`Pose/NormalForm.lean`, notes/cell24/solver-plan.md sections 2 and 4b)
moves `Φ` to `g Φ g' = phi m w` with `g, g'` symmetries of `P`, `m` in the chamber, `|w|∞ ≤ 1` and
`tr (phi m w * g'') ≤ tr (phi m w)` for every proper symmetry `g''`. If `w = 0`, `phi m w` is a
reflection and so is `Φ (g' g)`, which the hypothesis excludes. If `w ≠ 0`, the generic cover
(`Modules/Charts/Cover.lean`) with the 24-cell's chart data and its checked atlas gives a chain for
`phi m w`, and a chain for `g Φ g'` is one for `Φ`. The checked atlas is the hypothesis `hcert`:
every root's certificate is checked by compiled code (`native_decide`) in the certificate library
(`HigherDimensions.Certificates.cell24`, outside this library), which discharges it.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Charts

/-- The 24-cell's chart data satisfies the cover's conditions. -/
theorem chartData_valid : chartData.Valid :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The weights of the chart data as a matrix. -/
theorem chartData_weights : chartData.weights = fun k i =>
    !![1, -1, -1, -1; 0, 1, -1, 0; 0, 0, 1, -1; 0, 0, 0, 1] k i := by
  funext k i
  fin_cases k <;> fin_cases i <;> rfl

/-- The 24-cell's chamber is the chart data's. -/
theorem chamber_eq_chartData_chamber : chamber = chartData.chamber := by
  have h (m : V4) (k : Fin 4) : lam m k = chartData.lam m k := by
    fin_cases k <;> simp [lam, ChartData.lam, chartData_weights, Fin.sum_univ_four] <;> ring
  ext m
  change (∀ k, 0 ≤ lam m k) ↔ ∀ k, 0 ≤ chartData.lam m k
  simp only [h]

/-- **The cover.** Given the checked roots of the atlas (`hcert`, proved from the certificate chunks
outside this library), every improper orthogonal `Φ` such that no `Φ r` (`r` a symmetry) is a
reflection has an antipodal chain. -/
theorem hasAntipodalChain_of_improper
    (hcert : ∀ j, j < chartData.atlasSize → RootOK polytope chartData j)
    {Φ : M4} (hΦ : Φ ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (hdet : Φ.det = -1) (hr : ∀ r, IsSymmetry r → ¬ IsReflection (Φ * r)) :
    HasAntipodalChain Φ := by
  obtain ⟨g, g', hg, hg', m, w, heq, hm0, hm, hw, ht⟩ := exists_normalForm hΦ hdet
  refine HasAntipodalChain.of_mul_mul hg hg' ?_
  rw [heq]
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hm' : m ≠ 0 := fun h => by simp [h] at hm0
    have hrefl : IsReflection (g * Φ * g') := by rw [heq]; exact isReflection_phi_zero hm'
    obtain ⟨hs, hrefl'⟩ := isReflection_mul_of_isReflection_mul_mul hg hg' hrefl
    exact hr _ hs hrefl'
  rw [chamber_eq_chartData_chamber] at hm
  exact Charts.hasAntipodalChain_phi chartData_valid hcert hm hm0 hw hw0 ht

end Nieuwland.HigherDimensions.cell24.Proof
