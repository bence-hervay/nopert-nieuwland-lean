import HigherDimensions.Definitions.Nieuwland
import HigherDimensions.Modules.PlaneRotations
import HigherDimensions.Polytopes.Hypercube.Proof.Lower
import HigherDimensions.Polytopes.Hypercube.Proof.Rupert

/-!
# The Nieuwland number of the hypercube is at least `1 + 27 / 9ᵈ`

The hypercube scaled by `c ≥ 0` fits through the hypercube as soon as some rotation `R` gives every
axis screen length below `1 / c` (`fitsThrough_smul_of_screenLength`): the proof of
`isRupert_of_screenLength_lt_one` with the plug's corners `c (±1, …, ±1)`. The staircase does that
for `c = 1 + 27 / 9ᵈ` (`exists_mul_screenLength_lt`), so the scaled hypercube fits through
(`fitsThrough_smul`).

The scales that fit are at most `d` (`le_of_fitsThrough_smul`): the plug contains `± c Rᵀ e₀`
whose shadows `t ± c e₀` lie `2 c` apart along the first screen axis, and the hole's shadow is
no wider than `2 d` along it. So the supremum `nieuwland` is at least `1 + 27 / 9ᵈ`
(`le_nieuwland`).
-/

open Matrix Pointwise

namespace Nieuwland.HigherDimensions.Hypercube.Proof

/-- The scaled polytope is the scaled convex hull. -/
lemma hull_smul {d : ℕ} (c : ℝ) (P : Polytope d) : (P.smul c).hull = c • P.hull := by
  rw [Polytope.hull, Polytope.hull, Polytope.smul, Finset.coe_image, Set.image_smul,
    convexHull_smul]

/-- **The scaled hypercube fits through the hypercube** if some rotation `R` gives every axis
screen length below `1 / c`. The plug stays, the hole is turned by `R`, there is no move, and the
points `y` of the screen with `Rᵀ (y, 0)` in the open box `(-1, 1)ᵈ` separate the two shadows:
a corner `c y` of the plug's shadow has `|(Rᵀ (c y, 0))ₖ| ≤ c screenLength R k < 1`. -/
theorem fitsThrough_smul_of_screenLength {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R ∈ SO(n + 1)) {c : ℝ} (hc : 0 ≤ c) (hL : ∀ k, c * screenLength R k < 1) :
    ((polytope (n + 1)).smul c).FitsThrough (polytope (n + 1)) := by
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := Rᵀ.mulVecLin ∘ₗ lift n
  let B : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ => Set.Ioo (-1) 1
  refine Polytope.fitsThrough_of_isOpen_of_convex (one_mem _) hR 0 (U := f ⁻¹' B)
    ((isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage
      (LinearMap.continuous_of_finiteDimensional f))
    ((convex_pi fun _ _ => convex_Ioo (-1) 1).linear_preimage f) (fun w hw => ?_)
    (fun y (hy : f y ∈ B) => ?_)
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hv' : ∀ i : Fin n, |proj v i| ≤ 1 := fun i => by
      rcases mem_vertices.mp hv i.castSucc with h | h <;> simp [proj_apply_castSucc, h]
    change f (proj (1 *ᵥ (c • v)) + 0) ∈ B
    rw [one_mulVec, add_zero, show proj (c • v) = c • proj v from (projₗ (n + 1)).map_smul c v,
      map_smul]
    refine fun k _ => abs_lt.mp ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (abs_transpose_mulVec_lift_le R hv' k) hc).trans_lt (hL k)
  · refine ⟨f y, ?_, ?_⟩
    · rw [hull_eq]
      exact fun k _ => Set.Ioo_subset_Icc_self (hy k trivial)
    · have hRRt : R * Rᵀ = 1 :=
        (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp hR).1
      change proj (R *ᵥ (Rᵀ *ᵥ lift n y)) = y
      rw [mulVec_mulVec, hRRt, one_mulVec, proj_lift]

/-- The entries of an orthogonal matrix lie in `[-1, 1]`: its rows are unit vectors. -/
lemma abs_apply_le_one {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ orthogonalGroup (Fin d) ℝ) (i k : Fin d) : |R i k| ≤ 1 :=
  abs_le_one_of_dotProduct_self_eq_one
    (by simpa using mem_orthogonalGroup_iff_dotProduct.mp hR i i) k

/-- A turned point of the hypercube has coordinates in `[-d, d]`. -/
lemma abs_mulVec_le {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ)
    {x : Fin d → ℝ} (hx : x ∈ (polytope d).hull) (j : Fin d) : |(R *ᵥ x) j| ≤ d := by
  rw [hull_eq] at hx
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (le_of_eq (by simp) : ∑ _k : Fin d, (1 : ℝ) ≤ d))
  rw [abs_mul]
  exact (mul_le_mul (abs_apply_le_one hR j k) (abs_le.mpr (hx k (Set.mem_univ k))) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- **The scales that fit are at most `d`**: if the hypercube of `ℝⁿ⁺¹` (`n ≥ 1`) scaled by
`c > 0` fits through it, then `c ≤ n + 1`.

Proof steps:
* With the plug turned by `R₁`, the unit vector `e = R₁ᵀ (e₀, 0)` has coordinates in `[-1, 1]`, so
  `± c e` lie in the scaled hypercube, and their shadows are `t ± c e₀`.
* These lie in the hole's shadow: `proj (R₂ x±) = t ± c e₀` for points `x±` of the hypercube.
* So `2 c = (R₂ x₊)₀ - (R₂ x₋)₀ ≤ 2 (n + 1)` (`abs_mulVec_le`). -/
lemma le_of_fitsThrough_smul {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (h : ((polytope (n + 1)).smul c).FitsThrough (polytope (n + 1))) : c ≤ n + 1 := by
  obtain ⟨R₁, hR₁, R₂, hR₂, t, hsub⟩ := h
  let i₀ : Fin n := ⟨0, hn⟩
  set e : Fin (n + 1) → ℝ := R₁ᵀ *ᵥ lift n (Pi.single i₀ 1) with he_def
  have hR₁o := (mem_specialOrthogonalGroup_iff.mp hR₁).1
  have hRRt : R₁ * R₁ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hR₁o
  have hee : e ⬝ᵥ e = 1 := by
    rw [he_def, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hRRt, one_mulVec]
    simp [dotProduct, Fin.sum_univ_castSucc, lift_castSucc, lift_last, Pi.single_apply]
  have hmem : ∀ σ : ℝ, |σ| ≤ 1 → (σ * c) • e ∈ ((polytope (n + 1)).smul c).hull := by
    intro σ hσ
    rw [hull_smul, mul_comm, mul_smul]
    refine Set.smul_mem_smul_set ?_
    rw [hull_eq]
    intro k _
    have h1 := abs_le_one_of_dotProduct_self_eq_one hee k
    rw [Pi.smul_apply, smul_eq_mul]
    exact abs_le.mp ((abs_mul σ (e k)).trans_le
      ((mul_le_mul hσ h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have hsh : ∀ σ : ℝ, proj (R₁ *ᵥ ((σ * c) • e)) = (σ * c) • Pi.single i₀ 1 := by
    intro σ
    rw [mulVec_smul, he_def, mulVec_mulVec, hRRt, one_mulVec,
      show proj ((σ * c) • lift n (Pi.single i₀ 1)) = (σ * c) • proj (lift n (Pi.single i₀ 1))
        from (projₗ (n + 1)).map_smul _ _, proj_lift]
  have hhole : ∀ σ : ℝ, |σ| ≤ 1 →
      ∃ x ∈ (polytope (n + 1)).hull, (R₂ *ᵥ x) i₀.castSucc = σ * c + t i₀ := by
    intro σ hσ
    obtain ⟨x, hx, hxe⟩ := interior_subset (hsub ⟨_, hmem σ hσ, rfl⟩)
    refine ⟨x, hx, ?_⟩
    have := congrFun hxe i₀
    rw [Pi.add_apply, hsh σ] at this
    simpa [proj_apply_castSucc] using this
  have hR₂o := (mem_specialOrthogonalGroup_iff.mp hR₂).1
  obtain ⟨x₁, hx₁, h₁⟩ := hhole 1 (by norm_num)
  obtain ⟨x₂, hx₂, h₂⟩ := hhole (-1) (by norm_num)
  have b₁ := abs_le.mp (abs_mulVec_le hR₂o hx₁ i₀.castSucc)
  have b₂ := abs_le.mp (abs_mulVec_le hR₂o hx₂ i₀.castSucc)
  push_cast at b₁ b₂
  linarith [b₁.2, b₂.1]

/-- **The hypercube of `ℝᵈ` scaled by `1 + 27 / 9ᵈ` fits through it**, for `d ≥ 2`: the staircase
with the turns of `exists_mul_screenLength_lt`, its last row negated if needed
(`exists_mem_SO_row_eq`), and `fitsThrough_smul_of_screenLength`. -/
theorem fitsThrough_smul (d : ℕ) (hd : 2 ≤ d) :
    ((polytope d).smul (1 + 27 / 9 ^ d)).FitsThrough (polytope d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨c, s, hcs, hL⟩ := exists_mul_screenLength_lt n (by omega)
  obtain ⟨R, hR, hrows⟩ :=
    exists_mem_SO_row_eq (staircase_mem_orthogonalGroup hcs n) (Fin.last n)
  refine fitsThrough_smul_of_screenLength hR (by positivity) fun k => ?_
  rw [screenLength_congr (fun i => hrows _ (Fin.castSucc_lt_last i).ne)]
  exact hL k

/-- **The Nieuwland number of the hypercube of `ℝᵈ` is at least `1 + 27 / 9ᵈ`**, for `d ≥ 2`:
the scale fits (`fitsThrough_smul`), and the scales that fit are at most `d`
(`le_of_fitsThrough_smul`). -/
theorem le_nieuwland (d : ℕ) (hd : 2 ≤ d) : 1 + 27 / 9 ^ d ≤ (polytope d).nieuwland := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact le_csSup ⟨(n : ℝ) + 1, fun c hc => le_of_fitsThrough_smul (by omega) hc.2⟩
    ⟨by positivity, fitsThrough_smul _ hd⟩

end Nieuwland.HigherDimensions.Hypercube.Proof
