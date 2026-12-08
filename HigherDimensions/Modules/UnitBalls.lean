import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Group

/-!
# The `ℓ₁` and `ℓ∞` unit balls

The cross-polytope and the hypercube are the unit balls of the `ℓ₁` and the `ℓ∞` norm. The parts
used for their shadows:
- `l1`, the `ℓ₁` norm `∑ |yᵢ|`; its open unit ball is open (`isOpen_l1_lt_one`) and convex
  (`convex_l1_lt_one`);
- every point of `ℓ₁` norm at most `1` is a convex combination of the `±eᵢ`
  (`mem_convexHull_of_l1_le_one`, `d ≥ 1`);
- the convex hull of the points with all coordinates `±1` is the box `[-1, 1]ᵈ`
  (`convexHull_pi_neg_one_one`).
-/

namespace Nieuwland.HigherDimensions

variable {d : ℕ}

/-- The `ℓ₁` norm of `y ∈ ℝᵈ`, `∑ |yᵢ|`. -/
def l1 (y : Fin d → ℝ) : ℝ := ∑ i, |y i|

lemma l1_nonneg (y : Fin d → ℝ) : 0 ≤ l1 y :=
  Finset.sum_nonneg fun i _ => abs_nonneg (y i)

@[simp]
lemma l1_neg (y : Fin d → ℝ) : l1 (-y) = l1 y := by
  simp [l1]

lemma continuous_l1 : Continuous (l1 : (Fin d → ℝ) → ℝ) := by
  unfold l1
  fun_prop

/-- The `ℓ₁` norm is subadditive along convex combinations. -/
lemma l1_add_smul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (y z : Fin d → ℝ) :
    l1 (a • y + b • z) ≤ a * l1 y + b * l1 z := by
  simp only [l1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * y i + b * z i| ≤ |a * y i| + |b * z i| := abs_add_le _ _
    _ = a * |y i| + b * |z i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The open `ℓ₁` unit ball is open. -/
lemma isOpen_l1_lt_one : IsOpen {y : Fin d → ℝ | l1 y < 1} :=
  isOpen_lt continuous_l1 continuous_const

/-- The open `ℓ₁` unit ball is convex. -/
lemma convex_l1_lt_one : Convex ℝ {y : Fin d → ℝ | l1 y < 1} := by
  refine convex_iff_forall_pos.mpr fun y hy z hz a b ha hb hab => ?_
  have hy' : a * l1 y < a * 1 := mul_lt_mul_of_pos_left hy ha
  have hz' : b * l1 z < b * 1 := mul_lt_mul_of_pos_left hz hb
  have := l1_add_smul_le ha.le hb.le y z
  change l1 (a • y + b • z) < 1
  linarith

/-- **The closed `ℓ₁` unit ball lies in the convex hull of the `±eᵢ`** (`d ≥ 1`): if `S` contains
every `eᵢ` and `-eᵢ` and `∑ |xᵢ| ≤ 1`, then `x` is a convex combination of points of `S`. With
`σ = ∑ |xᵢ| > 0`, `x / σ` is the convex combination of the `± eᵢ` (the sign of `xᵢ`) with the
weights `|xᵢ| / σ`, and `x = σ (x / σ) + (1 - σ) 0`, where `0` is the midpoint of `e₀` and `-e₀`. -/
theorem mem_convexHull_of_l1_le_one (hd : 1 ≤ d) {S : Set (Fin d → ℝ)}
    (hS : ∀ i, Pi.single i 1 ∈ S ∧ Pi.single i (-1) ∈ S) {x : Fin d → ℝ} (hx : l1 x ≤ 1) :
    x ∈ convexHull ℝ S := by
  have hK : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  -- `zᵢ = ± eᵢ`, the sign of `xᵢ`: `|xᵢ| zᵢ = xᵢ eᵢ`
  let z : Fin d → Fin d → ℝ := fun i => Pi.single i (if 0 ≤ x i then 1 else -1)
  have hz : ∀ i, z i ∈ convexHull ℝ S := fun i => subset_convexHull ℝ S <| by
    by_cases h : 0 ≤ x i <;> simp [z, h, hS i]
  have hxz : ∀ i, |x i| • z i = Pi.single i (x i) := fun i => by
    by_cases h : 0 ≤ x i
    · simp [z, h, abs_of_nonneg h, ← Pi.single_smul]
    · simp [z, h, abs_of_neg (not_le.mp h), ← Pi.single_smul, Pi.single_neg]
  -- `0` is the midpoint of `e₀` and `-e₀`
  have h0 : (0 : Fin d → ℝ) ∈ convexHull ℝ S := by
    let i₀ : Fin d := ⟨0, hd⟩
    have := hK (subset_convexHull ℝ S (hS i₀).1) (subset_convexHull ℝ S (hS i₀).2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert this using 1
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    norm_num
  have hsum : ∑ i, |x i| • z i = x := by
    simp only [hxz, Finset.univ_sum_single]
  rcases (l1_nonneg x).eq_or_lt with hσ | hσ
  · -- `σ = 0`: `x = 0`
    have : ∀ i, |x i| = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i)).mp hσ.symm i
        (Finset.mem_univ i)
    rw [← hsum]
    simpa [this] using h0
  · have hmem : ∑ i, (|x i| / l1 x) • z i ∈ convexHull ℝ S :=
      hK.sum_mem (fun i _ => by positivity) (by rw [← Finset.sum_div]; exact div_self hσ.ne')
        (fun i _ => hz i)
    have hx' : l1 x • ∑ i, (|x i| / l1 x) • z i = x := by
      rw [Finset.smul_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
      rw [smul_smul, mul_div_cancel₀ _ hσ.ne']
    exact hx' ▸ hK.smul_mem_of_zero_mem h0 hmem ⟨hσ.le, hx⟩

/-- **The convex hull of the points with all coordinates `±1` is the box `[-1, 1]ᵈ`.** -/
theorem convexHull_pi_neg_one_one :
    convexHull ℝ (Set.univ.pi fun _ : Fin d => ({-1, 1} : Set ℝ)) =
      Set.univ.pi fun _ => Set.Icc (-1) 1 := by
  simp [convexHull_pair]

end Nieuwland.HigherDimensions
