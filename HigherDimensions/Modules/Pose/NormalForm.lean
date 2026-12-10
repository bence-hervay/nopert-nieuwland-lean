import HigherDimensions.Modules.Pose.Improper
import HigherDimensions.Modules.Pose.Symmetries
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The symmetry normal form of an improper map of `ℝ⁴`

A `ChamberGroup`: a finite group `G` of orthogonal maps of `ℝ⁴` that contains `-1`, with a chamber
`{x | 0 ≤ α ⬝ x for every wall normal α}` whose walls' reflections are in `G`, and a point `ρ`
strictly inside it. For the symmetries of a centrally symmetric polytope whose vertices span `ℝ⁴`
(`Polytope.chamberGroup`) only the walls and `ρ` are data.

**The normal form** (`ChamberGroup.exists_normalForm`): every improper orthogonal `Φ` has `g, g'` in
`G` with `g Φ g' = phi m w`, `m ≠ 0` in the chamber, `|wᵢ| ≤ 1`, and `phi m w` trace-maximal (no
proper `k ∈ G` has `tr (phi m w * k) > tr (phi m w)`). The steps:

1. a proper `g` maximising `tr (Φ g)` (finitely many); `tr (Φ g) ≥ 0`, since `±1` are proper;
2. the vector `m` that `Φ g` reverses (`exists_mulVec_eq_neg`);
3. an `h ∈ G` maximising `⟨h m, ρ⟩` puts `h m` in the chamber: across a wall `α` the reflection
   `s_α h` would do better (`exists_mulVec_mem_chamber`);
4. `Ψ = h Φ g hᵀ` reverses `h m`, keeps the trace and trace-maximality (conjugation permutes the
   proper elements of `G`), so `Ψ = phi (h m) w` with `tr Ψ ≥ 0`, i.e. `|w| ≤ 1` (`exists_phi_eq`).

Also: if `g Φ g'` is a reflection for orthogonal `g`, so is `Φ (g' g) = gᵀ (g Φ g') g`
(`isReflection_mul_of_isReflection_mul_mul`).
-/

open Matrix

namespace Nieuwland.HigherDimensions.Pose

/-- The reflection in the hyperplane `α^⊥`. -/
noncomputable def reflection {d : ℕ} (α : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 / (α ⬝ᵥ α)) • vecMulVec α α

/-- Example: the reflection in `(e₀ - e₁)^⊥` swaps `e₀` and `e₁`. -/
example : reflection ![1, -1, 0, 0] *ᵥ ![0, 1, 0, 0] = ![1, 0, 0, 0] := by
  ext i
  fin_cases i <;>
    norm_num [reflection, mulVec, dotProduct, Fin.sum_univ_four, vecMulVec_apply, one_apply]

/-- `⟨s_α v, ρ⟩ = ⟨v, ρ⟩ - 2 ⟨α, v⟩ ⟨α, ρ⟩ / ⟨α, α⟩`. -/
theorem reflection_mulVec_dotProduct {d : ℕ} (α v ρ : Fin d → ℝ) :
    (reflection α *ᵥ v) ⬝ᵥ ρ = v ⬝ᵥ ρ - 2 / (α ⬝ᵥ α) * (α ⬝ᵥ v) * (α ⬝ᵥ ρ) := by
  rw [reflection, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, sub_dotProduct,
    smul_dotProduct, op_smul_eq_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- If `g Φ g'` is a reflection and `g` is orthogonal, then `Φ (g' g) = gᵀ (g Φ g') g` is the
reflection in `(gᵀ m)^⊥`. -/
theorem isReflection_mul_of_isReflection_mul_mul {d : ℕ} {Φ g g' : Matrix (Fin d) (Fin d) ℝ}
    (hg : g ∈ orthogonalGroup (Fin d) ℝ) (h : IsReflection (g * Φ * g')) :
    IsReflection (Φ * (g' * g)) := by
  obtain ⟨m, hm, e⟩ := h
  have hgT : gᵀ ∈ orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact transpose_mul_self_of_mem_orthogonalGroup hg
  refine ⟨gᵀ *ᵥ m, fun h0 => hm ?_, ?_⟩
  · rw [← one_mulVec m, ← mul_transpose_self_of_mem_orthogonalGroup hg, ← mulVec_mulVec, h0,
      mulVec_zero]
  calc Φ * (g' * g) = gᵀ * (g * Φ * g') * g := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          transpose_mul_self_of_mem_orthogonalGroup hg, Matrix.one_mul, Matrix.mul_assoc]
    _ = 1 - (2 / ((gᵀ *ᵥ m) ⬝ᵥ (gᵀ *ᵥ m))) • vecMulVec (gᵀ *ᵥ m) (gᵀ *ᵥ m) := by
        rw [e, dotProduct_mulVec_mulVec_of_mem_orthogonalGroup hgT, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_one, transpose_mul_self_of_mem_orthogonalGroup hg,
          Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]

/-- A finite group of orthogonal maps of `ℝ⁴` containing `-1`, with a chamber: the cone
`{x | 0 ≤ α ⬝ x}` over the wall normals `α`, whose reflections are in the group, with `ρ` strictly
inside: `G` is the group, `walls` the normals of the chamber's walls, `ρ` a point strictly inside
the chamber. -/
structure ChamberGroup where
  G : Set (Matrix (Fin 4) (Fin 4) ℝ)
  finite : G.Finite
  orthogonal : ∀ g ∈ G, g ∈ orthogonalGroup (Fin 4) ℝ
  mul_mem : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G
  transpose_mem : ∀ g ∈ G, gᵀ ∈ G
  neg_one_mem : -1 ∈ G
  walls : List (Fin 4 → ℝ)
  reflection_mem : ∀ α ∈ walls, reflection α ∈ G
  ρ : Fin 4 → ℝ
  pos : ∀ α ∈ walls, 0 < α ⬝ᵥ ρ

namespace ChamberGroup

variable (S : ChamberGroup)

/-- The closed chamber: `0 ≤ α ⬝ x` for every wall normal `α`. -/
def chamber : Set (Fin 4 → ℝ) :=
  {x | ∀ α ∈ S.walls, 0 ≤ α ⬝ᵥ x}

/-- `Φ` is **trace-maximal**: no proper `g ∈ G` has `tr (Φ g) > tr Φ`. -/
def IsTraceMaximal (Φ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ g ∈ S.G, g.det = 1 → (Φ * g).trace ≤ Φ.trace

theorem det_neg_one : (-1 : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
  simp [det_neg]
  norm_num

theorem one_mem : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ S.G := by
  simpa using S.mul_mem _ S.neg_one_mem _ S.neg_one_mem

theorem det_mul_self {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g ∈ S.G) : g.det * g.det = 1 := by
  have h := congrArg det (mul_transpose_self_of_mem_orthogonalGroup (S.orthogonal g hg))
  rwa [det_mul, det_transpose, det_one] at h

/-- Step 1: a proper element of `G` maximising `tr (Φ g)`. -/
theorem exists_trace_max (Φ : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ g ∈ S.G, g.det = 1 ∧ ∀ k ∈ S.G, k.det = 1 → (Φ * k).trace ≤ (Φ * g).trace := by
  have hfin : {g | g ∈ S.G ∧ g.det = 1}.Finite := S.finite.subset fun g hg => hg.1
  obtain ⟨g, ⟨hg, hg1⟩, hmax⟩ := Set.exists_max_image _ (fun g => (Φ * g).trace) hfin
    ⟨-1, S.neg_one_mem, det_neg_one⟩
  exact ⟨g, hg, hg1, fun k hk hk1 => hmax k ⟨hk, hk1⟩⟩

/-- Step 3: an element of `G` moves `m` into the chamber (the one maximising `⟨h m, ρ⟩`). -/
theorem exists_mulVec_mem_chamber (m : Fin 4 → ℝ) : ∃ h ∈ S.G, h *ᵥ m ∈ S.chamber := by
  obtain ⟨h, hh, hmax⟩ := Set.exists_max_image S.G (fun h => (h *ᵥ m) ⬝ᵥ S.ρ) S.finite
    ⟨1, S.one_mem⟩
  refine ⟨h, hh, fun α hα => ?_⟩
  by_contra hneg
  push Not at hneg
  have hαρ := S.pos α hα
  have hαα : 0 < α ⬝ᵥ α := by
    have h0 : 0 ≤ α ⬝ᵥ α := Finset.sum_nonneg fun i _ => mul_self_nonneg (α i)
    rcases h0.lt_or_eq with h0 | h0
    · exact h0
    · rw [eq_comm, dotProduct_self_eq_zero] at h0
      simp [h0] at hαρ
  have h1 := hmax _ (S.mul_mem _ (S.reflection_mem α hα) _ hh)
  simp only [← mulVec_mulVec, reflection_mulVec_dotProduct] at h1
  have : 0 < 2 / (α ⬝ᵥ α) * -(α ⬝ᵥ (h *ᵥ m)) * (α ⬝ᵥ S.ρ) :=
    mul_pos (mul_pos (div_pos two_pos hαα) (neg_pos.mpr hneg)) hαρ
  linarith

/-- **The normal form.** Every improper orthogonal `Φ` has `g, g' ∈ G` with `g Φ g' = phi m w`,
`m ≠ 0` in the chamber, `|wᵢ| ≤ 1`, and `phi m w` trace-maximal.

Proof steps:
* 1. the trace-maximal partner `g`, with `tr (Φ g) ≥ 0`
* 2. the reversed vector `m`; 3. `h m` in the chamber
* 4. `Ψ = h Φ g hᵀ` -/
theorem exists_normalForm {Φ : Matrix (Fin 4) (Fin 4) ℝ} (hΦ : Φ ∈ orthogonalGroup (Fin 4) ℝ)
    (hdet : Φ.det = -1) :
    ∃ g ∈ S.G, ∃ g' ∈ S.G, ∃ (m : Fin 4 → ℝ) (w : Fin 3 → ℝ), g * Φ * g' = phi m w ∧ m ≠ 0 ∧
      m ∈ S.chamber ∧ (∀ i, |w i| ≤ 1) ∧ S.IsTraceMaximal (phi m w) := by
  obtain ⟨g, hg, hg1, hmax⟩ := S.exists_trace_max Φ
  have htr : 0 ≤ (Φ * g).trace := by
    have h1 := hmax 1 S.one_mem det_one
    have h2 := hmax (-1) S.neg_one_mem det_neg_one
    rw [Matrix.mul_one] at h1
    rw [Matrix.mul_neg, Matrix.mul_one, trace_neg] at h2
    linarith
  have hΦ₁ : Φ * g ∈ orthogonalGroup (Fin 4) ℝ := Submonoid.mul_mem _ hΦ (S.orthogonal g hg)
  have hdet₁ : (Φ * g).det = -1 := by rw [det_mul, hdet, hg1, mul_one]
  obtain ⟨m, hm0, hm⟩ := exists_mulVec_eq_neg hΦ₁ hdet₁
  obtain ⟨h, hh, hch⟩ := S.exists_mulVec_mem_chamber m
  have hhO := S.orthogonal h hh
  have hhT := transpose_mul_self_of_mem_orthogonalGroup hhO
  have hΨ : h * (Φ * g) * hᵀ ∈ orthogonalGroup (Fin 4) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hhO hΦ₁) (S.orthogonal _ (S.transpose_mem h hh))
  have hdetΨ : (h * (Φ * g) * hᵀ).det = -1 := by
    rw [det_mul, det_mul, det_transpose, hdet₁]
    linear_combination (-1 : ℝ) * S.det_mul_self hh
  have hΨm : (h * (Φ * g) * hᵀ) *ᵥ (h *ᵥ m) = -(h *ᵥ m) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hhT, Matrix.mul_one, ← mulVec_mulVec,
      hm, mulVec_neg]
  have htrΨ : (h * (Φ * g) * hᵀ).trace = (Φ * g).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hhT, Matrix.one_mul]
  have hm' : h *ᵥ m ≠ 0 := fun h0 => hm0 (by
    rw [← one_mulVec m, ← hhT, ← mulVec_mulVec, h0, mulVec_zero])
  obtain ⟨w, hw⟩ := exists_phi_eq hΨ hdetΨ hm' hΨm (by linarith)
  refine ⟨h, hh, g * hᵀ, S.mul_mem _ hg _ (S.transpose_mem h hh), h *ᵥ m, w, ?_, hm', hch,
    fun i => abs_le_one_of_trace_phi_nonneg hm' (by rw [← hw, htrΨ]; exact htr) i, ?_⟩
  · rw [← hw]
    simp only [Matrix.mul_assoc]
  · intro k hk hk1
    rw [← hw, htrΨ]
    have hk' : hᵀ * k * h ∈ S.G := S.mul_mem _ (S.mul_mem _ (S.transpose_mem h hh) _ hk) _ hh
    have hk1' : (hᵀ * k * h).det = 1 := by
      rw [det_mul, det_mul, det_transpose, hk1, mul_one, mul_comm]
      exact S.det_mul_self hh
    have e : (h * (Φ * g) * hᵀ * k).trace = (Φ * (g * (hᵀ * k * h))).trace := by
      rw [show h * (Φ * g) * hᵀ * k = h * (Φ * g * hᵀ * k) by simp only [Matrix.mul_assoc],
        trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hmax _ (S.mul_mem _ hg _ hk') (by rw [det_mul, hg1, hk1', one_mul])

end ChamberGroup

/-- The symmetries of a centrally symmetric polytope of `ℝ⁴` whose vertices span `ℝ⁴`, with a
chamber whose walls' reflections are symmetries and a point `ρ` strictly inside it. -/
def _root_.Nieuwland.HigherDimensions.Polytope.chamberGroup (P : Polytope 4)
    (hspan : Submodule.span ℝ (P.vertices : Set (Fin 4 → ℝ)) = ⊤)
    (hneg : ∀ p ∈ P.vertices, -p ∈ P.vertices) (walls : List (Fin 4 → ℝ))
    (hwalls : ∀ α ∈ walls, P.IsSymmetry (reflection α)) (ρ : Fin 4 → ℝ)
    (hpos : ∀ α ∈ walls, 0 < α ⬝ᵥ ρ) : ChamberGroup where
  G := {g | P.IsSymmetry g}
  finite := finite_isSymmetry hspan
  orthogonal _ hg := hg.1
  mul_mem _ hg _ hh := Polytope.IsSymmetry.mul hg hh
  transpose_mem _ hg := Polytope.IsSymmetry.transpose hg
  neg_one_mem := Polytope.IsSymmetry.neg_one hneg
  walls := walls
  reflection_mem := hwalls
  ρ := ρ
  pos := hpos

end Nieuwland.HigherDimensions.Pose
