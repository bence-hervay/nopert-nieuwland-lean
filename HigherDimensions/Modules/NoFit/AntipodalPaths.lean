import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# Antipodal paths meet every hyperplane through 0

A polygonal path from `y` to `-y` crosses every hyperplane through `0`. A linear functional `f`
has opposite signs at the two ends (`f (-y) = -f y`), so it changes sign along some segment of the
path and vanishes at a point of that segment. This discrete intermediate value theorem is the
topological half of the loop criterion (notes/cell24.md, V1): a path from `y` to `-y` inside a set
`A` meets every hyperplane through `0` inside `A`.

- `exists_mem_segment_eq_zero`: `f` vanishes on a segment whose ends it does not see with the same
  strict sign;
- `exists_mem_eq_zero_of_antipodalPath`: the path `y₀, …, y_k, -y₀`, segment by segment in `A`,
  meets the kernel of every linear functional in `A`.
-/

namespace Nieuwland.HigherDimensions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear functional with values of opposite signs (`f a * f b ≤ 0`) at the ends of a segment
vanishes at a point of the segment. -/
theorem exists_mem_segment_eq_zero (f : E →ₗ[ℝ] ℝ) {a b : E} (h : f a * f b ≤ 0) :
    ∃ z ∈ segment ℝ a b, f z = 0 := by
  have h0 : (0 : ℝ) ∈ segment ℝ (f a) (f b) := by
    rw [segment_eq_uIcc, Set.mem_uIcc]
    rcases lt_trichotomy (f b) 0 with hb | hb | hb
    · exact Or.inr ⟨hb.le, by nlinarith⟩
    · rcases le_total (f a) 0 with ha | ha
      · exact Or.inl ⟨ha, hb.ge⟩
      · exact Or.inr ⟨hb.le, ha⟩
    · exact Or.inl ⟨by nlinarith, hb.le⟩
  obtain ⟨z, hz, hfz⟩ : (0 : ℝ) ∈ f.toAffineMap '' segment ℝ a b := by rwa [image_segment]
  exact ⟨z, hz, hfz⟩

/-- **An antipodal path meets every hyperplane through `0`.** If the polygonal path
`y₀, y₁, …, y_k, -y₀` lies in `A` segment by segment, every linear functional `f` vanishes at a
point of `A`.

Proof steps:
* More generally, for a path `y₀, …, y_k, e` with `f e * f y₀ ≤ 0`, by induction on `k`.
* `f y₁` has the strict sign of `f y₀`, so the rest of the path starts on the same side. -/
theorem exists_mem_eq_zero_of_antipodalPath (f : E →ₗ[ℝ] ℝ) {A : Set E} {k : ℕ}
    (y : Fin (k + 1) → E) (hstep : ∀ i : Fin k, segment ℝ (y i.castSucc) (y i.succ) ⊆ A)
    (hlast : segment ℝ (y (Fin.last k)) (-y 0) ⊆ A) : ∃ z ∈ A, f z = 0 := by
  suffices H : ∀ (k : ℕ) (y : Fin (k + 1) → E) (e : E), f e * f (y 0) ≤ 0 →
      (∀ i : Fin k, segment ℝ (y i.castSucc) (y i.succ) ⊆ A) →
      segment ℝ (y (Fin.last k)) e ⊆ A → ∃ z ∈ A, f z = 0 from
    H k y (-y 0) (by rw [map_neg]; nlinarith [sq_nonneg (f (y 0))]) hstep hlast
  intro k
  induction k with
  | zero =>
    intro y e he _ hlast
    obtain ⟨z, hz, hfz⟩ := exists_mem_segment_eq_zero f (a := y 0) (b := e) (by linarith)
    exact ⟨z, hlast hz, hfz⟩
  | succ k ih =>
    intro y e he hstep hlast
    by_cases h01 : f (y 0) * f (y (Fin.succ 0)) ≤ 0
    · obtain ⟨z, hz, hfz⟩ := exists_mem_segment_eq_zero f h01
      exact ⟨z, hstep 0 (by simpa using hz), hfz⟩
    · refine ih (fun i => y i.succ) e ?_ (fun i => hstep i.succ) hlast
      have h0 : f (y 0) ≠ 0 := by rintro h; simp [h] at h01
      have hsq : 0 < f (y 0) ^ 2 := by positivity
      have key : f e * f (y (Fin.succ 0)) * f (y 0) ^ 2 =
          (f e * f (y 0)) * (f (y 0) * f (y (Fin.succ 0))) := by ring
      have : f e * f (y (Fin.succ 0)) * f (y 0) ^ 2 ≤ 0 :=
        key ▸ mul_nonpos_of_nonpos_of_nonneg he (not_le.mp h01).le
      nlinarith

/-! ## Example -/

/-- Every line through `0` in the plane meets the path `e₁ → e₂ → -e₁` (`k = 1`: the step
`e₁ → e₂` and the closing step `e₂ → -e₁`). -/
example (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) :
    ∃ z ∈ segment ℝ ![1, 0] ![0, 1] ∪ segment ℝ ![0, 1] (-![1, 0]), f z = 0 :=
  exists_mem_eq_zero_of_antipodalPath f ![![1, 0], ![0, 1]]
    (fun i => by obtain rfl := Subsingleton.elim i 0; exact Set.subset_union_left)
    Set.subset_union_right

end Nieuwland.HigherDimensions
