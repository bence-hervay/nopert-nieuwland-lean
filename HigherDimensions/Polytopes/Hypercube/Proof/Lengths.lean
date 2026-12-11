import HigherDimensions.Polytopes.Hypercube.Staircase
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The screen lengths of the staircase

The screen lengths of `staircase c s n` in closed form (`screenLength_staircase`). With
`aᵢ = |c i|` and `bᵢ = |s i|`, the **tail** at `k` is
`tail c s n k = ∑_{k ≤ i < n} aᵢ ∏_{k ≤ l < i} b_l`, so that `tail c s n n = 0` and
`tail c s n k = a_k + b_k tail c s n (k + 1)` for `k < n` (`tail_eq`). Then axis `0` has screen
length `tail c s n 0`, and axis `k ≥ 1` has `b_{k-1} + a_{k-1} tail c s n k`: in the step that
creates axis `k` it gets `b_{k-1}`, and each later step `i` adds `aᵢ` times its entry in the view
direction, `a_{k-1} ∏_{k ≤ l < i} b_l`.

With the angles `φᵢ` of `Hypercube.staircase`, `aᵢ = |sin φᵢ|` and `bᵢ = |cos φᵢ|`.
-/

open Matrix Finset

namespace Nieuwland.HigherDimensions.Hypercube.Proof

/-- The tail `∑_{k ≤ i < n} |c i| ∏_{k ≤ l < i} |s l|`: what the steps `k, …, n - 1` add to the
screen length of an axis, per unit of its entry in the view direction after step `k - 1`. -/
noncomputable def tail (c s : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ Ico k n, |c i| * ∏ l ∈ Ico k i, |s l|

/-- The entry of a new axis in the view direction: `1` for axis `0`, `|c (k - 1)|` for axis
`k ≥ 1`. -/
noncomputable def headSin (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => |c k|

/-- The screen length of a new axis: `0` for axis `0`, `|s (k - 1)|` for axis `k ≥ 1`. -/
noncomputable def headCos (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => |s k|

/-- Tails are nonnegative. -/
lemma tail_nonneg (c s : ℕ → ℝ) (n k : ℕ) : 0 ≤ tail c s n k :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ => abs_nonneg _)

/-- The tail of no steps is `0`. -/
@[simp]
lemma tail_self (c s : ℕ → ℝ) (n : ℕ) : tail c s n n = 0 := by
  simp [tail]

/-- **The tail recursion** `tail k = |c k| + |s k| tail (k + 1)` for `k < n`. -/
lemma tail_eq (c s : ℕ → ℝ) {n k : ℕ} (hk : k < n) :
    tail c s n k = |c k| + |s k| * tail c s n (k + 1) := by
  rw [tail, sum_eq_sum_Ico_succ_bot hk, Ico_self, prod_empty, mul_one, tail, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [prod_eq_prod_Ico_succ_bot (by simp at hi; omega)]
  ring

/-- The tail grows by the new step: `tail (n + 1) k = tail n k + |c n| ∏_{k ≤ l < n} |s l|`. -/
lemma tail_succ (c s : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    tail c s (n + 1) k = tail c s n k + |c n| * ∏ l ∈ Ico k n, |s l| := by
  rw [tail, sum_Ico_succ_top hk, tail]

/-- **The screen lengths of the staircase**: axis `k` has screen length
`headCos s k + headSin c k * tail c s n k`, and its entry in the view direction has absolute value
`headSin c k ∏_{k ≤ l < n} |s l|`. -/
theorem screenLength_staircase (c s : ℕ → ℝ) (n : ℕ) (k : Fin (n + 1)) :
    screenLength (staircase c s n) k = headCos s k + headSin c k * tail c s n k ∧
      |staircase c s n (Fin.last n) k| = headSin c k * ∏ l ∈ Ico (k : ℕ) n, |s l| := by
  induction n with
  | zero =>
    obtain rfl : k = Fin.last 0 := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    simp [staircase, screenLength_succ, headCos, headSin, tail]
  | succ n ih =>
    induction k using Fin.lastCases with
    | last =>
      simp [staircase, screenLength_tiltUp_last, headCos, headSin]
    | cast k =>
      obtain ⟨ih₁, ih₂⟩ := ih k
      have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
      refine ⟨?_, ?_⟩
      · rw [staircase, screenLength_tiltUp_castSucc, ih₁, ih₂, Fin.val_castSucc, tail_succ c s hk]
        ring
      · rw [staircase, tiltUp_last, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, abs_mul, ih₂,
          Fin.val_castSucc, prod_Ico_succ_top hk]
        ring

/-- Axis `0` has screen length `tail c s n 0`. -/
lemma screenLength_staircase_zero (c s : ℕ → ℝ) (n : ℕ) :
    screenLength (staircase c s n) 0 = tail c s n 0 := by
  simpa [headCos, headSin] using (screenLength_staircase c s n 0).1

/-- Axis `j + 1` has screen length `|s j| + |c j| tail c s n (j + 1)`. -/
lemma screenLength_staircase_succ (c s : ℕ → ℝ) {n j : ℕ} (hj : j < n) :
    screenLength (staircase c s n) ⟨j + 1, by omega⟩ = |s j| + |c j| * tail c s n (j + 1) := by
  simpa [headCos, headSin] using (screenLength_staircase c s n ⟨j + 1, by omega⟩).1

/-- The staircase is orthogonal when every turn has `c i ^ 2 + s i ^ 2 = 1`. -/
theorem staircase_mem_orthogonalGroup {c s : ℕ → ℝ} (hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1)
    (n : ℕ) : staircase c s n ∈ orthogonalGroup (Fin (n + 1)) ℝ := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact tiltUp_mem_orthogonalGroup ih (hcs n)

end Nieuwland.HigherDimensions.Hypercube.Proof
