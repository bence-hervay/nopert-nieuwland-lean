import HigherDimensions.Definitions.Rupertness
import HigherDimensions.Modules.Squeeze
import HigherDimensions.Polytopes.Simplex.Definition
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The regular simplex is Rupert: the proof

The simplex `S` in `ℝᵈ` has the vertices `e₀, …, e_{d-1}` and the apex `c (1, …, 1)`,
`c = (1 - √(d + 1)) / d`. Let `u = (1, …, 1) / √d`.

**The hole** is `S` seen along `u`, through the facet `F = conv (e₀, …, e_{d-1})`: it is turned by
a rotation `R` with last row `u` (`exists_mem_SO_last_eq`), so its shadow contains the shadow of
`F`. Going back with `Rᵀ`, a point `y` of the screen is the shadow of the point
`Rᵀ (y, 0) + (1, …, 1) / d` of the hyperplane `∑ xᵢ = 1`, which lies in `F` when its coordinates,
its barycentric coordinates in `F`, are positive. These `y` form the open convex set `U` that
separates the two shadows.

**The plug** is `S` turned by `W = U' T`: first the tilt `T` by a small angle `θ` in the plane of
`u` and a unit vector `a ⊥ u`, then a turn `U'` that keeps `u` (`sin θ = 1 / (4d)`,
`exists_tilt`). Back from the screen, the shadow of `W eⱼ` moved by `s = t - sin θ / √d U' a` is
`U' (eⱼ - δ aⱼ a) + t`, `δ = 1 - cos θ`: the tilt squeezes the facet `F` along `a` by `δ`, and the
squeezed facet fits inside `F` after the turn `U'` and the move `t` (`squeezeFits`). The apex
`c (1, …, 1)` lies on the view line of the centre `(1, …, 1) / d` of `F`; tilted by `θ`, its
barycentric coordinates become `1 / d + tᵢ - sin θ √((d + 1) / d) (U' a)ᵢ`, all above
`15 / (32 d)` as `tᵢ ≥ -δ ≥ -1 / (32 d)`.

If `W` has determinant `-1`, swapping two coordinates first makes it a rotation and turns the
simplex into itself (`exists_mem_SO_vertices`).
-/

open Matrix

namespace Nieuwland.HigherDimensions.Simplex.Proof

/-- The vertices of the simplex: the apex `c (1, …, 1)` and the unit vectors. -/
lemma mem_vertices {d : ℕ} {v : Fin d → ℝ} :
    v ∈ (polytope d).vertices ↔ v = (fun _ => (1 - √(d + 1)) / d) ∨ ∃ j, v = Pi.single j 1 := by
  simp [polytope, eq_comm]

/-- **A rotation with a given last row** `u`, a unit vector of `ℝᵏ⁺¹` (`k ≥ 1`): a reflection takes
`u` to `e_k`, so its last row is `u`; then negate row `0` if needed. -/
lemma exists_mem_SO_last_eq {k : ℕ} (hk : 1 ≤ k) {u : Fin (k + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∃ R ∈ SO(k + 1), R (Fin.last k) = u := by
  obtain ⟨Q, hQ, hQu⟩ := exists_mem_orthogonalGroup_mulVec_eq (p := u)
    (q := Pi.single (Fin.last k) 1) (by rw [hu, single_one_dotProduct, Pi.single_eq_same])
  have hrow : Q (Fin.last k) = u := by
    have h1 : Qᵀ *ᵥ (Q *ᵥ u) = u := by
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hQ, one_mulVec]
    rw [hQu, mulVec_single_one] at h1
    rw [← h1]
    rfl
  obtain ⟨R, hR, hRrow⟩ := exists_mem_SO_row_eq hQ 0
  refine ⟨R, hR, ?_⟩
  rw [hRrow _ fun h => ?_, hrow]
  have := congrArg Fin.val h
  simp only [Fin.val_last, Fin.val_zero] at this
  omega

/-- **A rotation that turns the simplex into itself as needed**: for an orthogonal `W`, either `W`
or `W` after swapping the coordinates `0` and `1` is a rotation, and both send the vertices onto
the same points. -/
lemma exists_mem_SO_vertices {n : ℕ} {W : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℝ}
    (hW : W ∈ orthogonalGroup (Fin (n + 1 + 1)) ℝ) :
    ∃ W' ∈ SO(n + 1 + 1), ∀ v ∈ (polytope (n + 1 + 1)).vertices,
      ∃ v' ∈ (polytope (n + 1 + 1)).vertices, W' *ᵥ v = W *ᵥ v' := by
  rcases det_eq_one_or_eq_neg_one hW with h | h
  · exact ⟨W, mem_specialOrthogonalGroup_iff.mpr ⟨hW, h⟩, fun v hv => ⟨v, hv, rfl⟩⟩
  have h01 : (0 : Fin (n + 1 + 1)) ≠ 1 := fun h => by simpa using congrArg Fin.val h
  set σ := Equiv.swap (0 : Fin (n + 1 + 1)) 1
  have hP : σ.permMatrix ℝ ∈ orthogonalGroup (Fin (n + 1 + 1)) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel,
      permMatrix_one]
  refine ⟨W * σ.permMatrix ℝ, mem_specialOrthogonalGroup_iff.mpr ⟨mul_mem hW hP, ?_⟩,
    fun v hv => ⟨v ∘ σ, ?_, by rw [← mulVec_mulVec, permMatrix_mulVec]⟩⟩
  · rw [det_mul, h, det_permutation, Equiv.Perm.sign_swap h01]
    simp
  · rcases mem_vertices.mp hv with rfl | ⟨j, rfl⟩
    · exact mem_vertices.mpr (Or.inl rfl)
    · refine mem_vertices.mpr (Or.inr ⟨σ j, ?_⟩)
      funext k
      simp [Pi.single_apply, σ, Equiv.swap_apply_eq_iff]

/-- `proj` is additive. -/
lemma proj_add {d : ℕ} (x y : Fin d → ℝ) : proj (x + y) = proj x + proj y :=
  map_add (projₗ d) x y

/-- A point with nonnegative coordinates summing to `1` lies in the simplex: it is a convex
combination of the unit vectors. -/
lemma mem_hull_of_nonneg {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    x ∈ (polytope d).hull := by
  rw [pi_eq_sum_univ x]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => hx i) hs fun i _ => subset_convexHull ℝ _ ?_
  exact mem_vertices.mpr (Or.inr ⟨i, by funext k; simp [Pi.single_apply, eq_comm]⟩)

/-- The lift of a shadow: `(proj z, 0) = z - z_k e_k`. -/
lemma lift_proj {k : ℕ} (z : Fin (k + 1) → ℝ) :
    lift k (proj z) = z - z (Fin.last k) • Pi.single (Fin.last k) 1 := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [proj_apply_castSucc, (Fin.castSucc_lt_last i).ne]

/-- **Back from the screen**: for an orthogonal `R` with last row `u`, the shadow of `R z`, lifted
and turned back, is `z` less its component along `u`. -/
lemma transpose_mulVec_lift_proj {k : ℕ} {R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hR : R ∈ orthogonalGroup (Fin (k + 1)) ℝ) {u : Fin (k + 1) → ℝ} (hu : R (Fin.last k) = u)
    (z : Fin (k + 1) → ℝ) : Rᵀ *ᵥ lift k (proj (R *ᵥ z)) = z - (u ⬝ᵥ z) • u := by
  rw [lift_proj, mulVec_sub, mulVec_smul, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hR,
    one_mulVec, mulVec_single_one]
  congr 2
  rw [← hu]
  rfl

/-- A small tilt: `cos θ = cs`, `sin θ = sn = D / 4`, and `δ = 1 - cs ≤ D / 32`. -/
lemma exists_tilt {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 1 / 2) :
    ∃ cs sn : ℝ, cs ^ 2 + sn ^ 2 = 1 ∧ 0 ≤ sn ∧ sn ≤ D / 4 ∧ 0 < 1 - cs ∧ 1 - cs ≤ D / 32 := by
  have hsn : (D / 4) ^ 2 ≤ 1 / 64 := by nlinarith
  obtain ⟨cs, hcs0, hcs2⟩ : ∃ cs : ℝ, 0 ≤ cs ∧ cs ^ 2 = 1 - (D / 4) ^ 2 :=
    ⟨√(1 - (D / 4) ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have hcs1 : cs < 1 :=
    (sq_lt_sq₀ hcs0 zero_le_one).mp (by rw [hcs2, one_pow]; nlinarith)
  refine ⟨cs, D / 4, by linarith, by positivity, le_rfl, by linarith, ?_⟩
  nlinarith [mul_nonneg hcs0 (sub_nonneg.mpr hcs1.le)]

/-- The regular `d`-simplex is Rupert for every `d ≥ 2`. -/
theorem isRupert (d : ℕ) (hd : 2 ≤ d) : (polytope d).IsRupert := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 + 1 := ⟨d - 2, by omega⟩
  -- `N = d` as a real number, and the view direction `u = r (1, …, 1)`, `r = 1 / √N`
  set N : ℝ := ((n + 1 + 1 : ℕ) : ℝ) with hN
  have hN2 : (2 : ℝ) ≤ N := by
    rw [hN]
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hN0 : 0 < N := by linarith
  have hD : 1 / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 * N = 1 :=
    ⟨1 / √N, by positivity, by
      rw [div_pow, Real.sq_sqrt hN0.le, one_pow, div_mul_cancel₀ _ hN0.ne']⟩
  have hr2' : r ^ 2 = 1 / N := (eq_div_iff hN0.ne').mpr hr2
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1 + 1) → ℝ, u = r • 1 := ⟨_, rfl⟩
  have hui : ∀ i, u i = r := fun i => by simp [hu]
  have hu1 : u ⬝ᵥ 1 = r * N := by simp [hu, hN]
  have huu : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, one_dotProduct_one, smul_eq_mul, smul_eq_mul,
      Fintype.card_fin, ← hN]
    linear_combination hr2
  -- the tilt by `θ` (`cos θ = cs`, `sin θ = sn`) and the squeezed facet's fit
  obtain ⟨cs, sn, hcs, hsn0, hsn, hδ0, hδ⟩ := exists_tilt (by positivity) hD
  have hS : SqueezeFits (n + 1 + 1) (1 - cs) := squeezeFits n hδ0 (by linarith)
  obtain ⟨U, hU, a, t, hU1, ha, has, hts, ht, hpos⟩ := hS
  have hua : u ⬝ᵥ a = 0 := by rw [hu, smul_dotProduct, one_dotProduct, has, smul_zero]
  have ha1 : a ⬝ᵥ 1 = 0 := by rw [dotProduct_one, has]
  have hUu : U *ᵥ u = u := by rw [hu, mulVec_smul, hU1]
  have hUa : ∀ i, (U *ᵥ a) i ≤ 1 := fun i =>
    (abs_le.mp (abs_le_one_of_dotProduct_self_eq_one (by rw [dotProduct_mulVec_mulVec hU, ha]) i)).2
  -- the hole's turn `R`, with last row `u`
  obtain ⟨R, hRSO, hRu⟩ := exists_mem_SO_last_eq (k := n + 1) (by omega) huu
  have hR : R ∈ orthogonalGroup (Fin (n + 1 + 1)) ℝ := (mem_specialOrthogonalGroup_iff.mp hRSO).1
  -- the plug's turn `U T`, `T` the tilt in the plane of `u` and `a`, and the move `s`
  have hT : planeRot u a cs sn ∈ orthogonalGroup (Fin (n + 1 + 1)) ℝ :=
    planeRot_mem_orthogonalGroup huu ha hua hcs
  obtain ⟨W', hW', hW'v⟩ := exists_mem_SO_vertices (mul_mem hU hT)
  obtain ⟨s, hs⟩ : ∃ s : Fin (n + 1 + 1) → ℝ, s = t - (sn * r) • (U *ᵥ a) := ⟨_, rfl⟩
  have hsi : ∀ i, s i = t i - sn * r * (U *ᵥ a) i := fun i => by simp [hs]
  have hus : u ⬝ᵥ s = 0 := by
    rw [hs, dotProduct_sub, dotProduct_smul, dotProduct_mulVec_of_mulVec_eq hU hUu, hua, hu,
      smul_dotProduct, one_dotProduct, hts]
    simp
  -- the open convex set `U` between the shadows: the `y` with `Rᵀ (y, 0) + (1, …, 1) / N` positive
  let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1 + 1) → ℝ) := Rᵀ.mulVecLin ∘ₗ lift (n + 1)
  let B : Set (Fin (n + 1 + 1) → ℝ) := Set.univ.pi fun _ => Set.Ioi (-(1 / N))
  refine Polytope.fitsThrough_of_isOpen_of_convex (mul_mem hRSO hW') hRSO (proj (R *ᵥ s))
    (U := f ⁻¹' B)
    ((isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).preimage
      (LinearMap.continuous_of_finiteDimensional f))
    ((convex_pi fun _ _ => convex_Ioi _).linear_preimage f) (fun v hv => ?_)
    (fun y (hy : f y ∈ B) => ?_)
  · -- the plug: back from the screen, its vertices are `z - (u · z) u`, `z = U T v + s`
    obtain ⟨v', hv', hWv⟩ := hW'v v hv
    have hadd : proj ((R * W') *ᵥ v) + proj (R *ᵥ s) =
        proj (R *ᵥ ((U * planeRot u a cs sn) *ᵥ v' + s)) := by
      rw [← mulVec_mulVec, hWv, mulVec_add, proj_add]
    change Rᵀ *ᵥ lift (n + 1) (proj ((R * W') *ᵥ v) + proj (R *ᵥ s)) ∈ B
    rw [hadd, transpose_mulVec_lift_proj hR hRu]
    intro i _
    change -(1 / N) < _
    rcases mem_vertices.mp hv' with rfl | ⟨j, rfl⟩
    · -- the apex `c (1, …, 1)`: its shadow stays near the centre of the facet
      rw [← hN]
      obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (1 - √(N + 1)) / N := ⟨_, rfl⟩
      have hc₀N : c₀ * N = 1 - √(N + 1) := by rw [hc₀, div_mul_cancel₀ _ hN0.ne']
      rw [← hc₀, show (fun _ : Fin (n + 1 + 1) => c₀) = c₀ • (1 : Fin (n + 1 + 1) → ℝ) from by
        funext; simp]
      rw [mulVec_smul, ← mulVec_mulVec, planeRot_mulVec, mulVec_add, mulVec_add, mulVec_smul,
        mulVec_smul, hUu, hU1, hu1, ha1]
      simp only [dotProduct_add, dotProduct_smul, huu, hua, hus, hu1,
        dotProduct_mulVec_of_mulVec_eq hU hUu, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, hui, hsi]
      -- `c₀ N = 1 - √(N + 1)` and `r √(N + 1) ≤ 2`
      have hk : r * √(N + 1) ≤ 2 := by
        refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, hr2, mul_one, hr2']
        linarith
      have h_a : c₀ * (r ^ 2 * N) = c₀ := by rw [hr2, mul_one]
      have h_b : sn * r * (U *ᵥ a) i * (c₀ * N) = sn * r * (U *ᵥ a) i * (1 - √(N + 1)) := by
        rw [hc₀N]
      have h_d : sn * (r * √(N + 1)) * (U *ᵥ a) i ≤ sn * 2 :=
        (mul_le_mul_of_nonneg_left (hUa i) (mul_nonneg hsn0 (by positivity))).trans
          (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hk hsn0)
      have hN' : 0 < 1 / N := by positivity
      linarith [ht i]
    · -- a unit vector `eⱼ`: the squeezed facet's vertex
      rw [← mulVec_mulVec, planeRot_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hUu]
      simp only [dotProduct_add, dotProduct_smul, dotProduct_mulVec_of_mulVec_eq hU hUu, huu, hua,
        hus, dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hui,
        hsi]
      have h1 := hpos j i
      simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      linarith
  · -- the hole: `x = Rᵀ (y, 0) + (1, …, 1) / N` lies in the facet `F`, and `R x` has shadow `y`
    have hRu' : R *ᵥ u = Pi.single (Fin.last (n + 1)) 1 := by
      funext i
      rw [← hRu]
      change R i ⬝ᵥ R (Fin.last _) = _
      rw [mem_orthogonalGroup_iff_dotProduct.mp hR i _]
      simp [Pi.single_apply]
    have hR1 : R *ᵥ 1 = r⁻¹ • Pi.single (Fin.last (n + 1)) 1 := by
      rw [← hRu', ← mulVec_smul, hu, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    refine ⟨Rᵀ *ᵥ lift (n + 1) y + (1 / N) • 1, ?_, ?_⟩
    · refine mem_hull_of_nonneg (fun i => ?_) ?_
      · have := hy i trivial
        simp only [Set.mem_Ioi] at this
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        change -(1 / N) < (Rᵀ *ᵥ lift (n + 1) y) i at this
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← one_dotProduct, dotProduct_mulVec, vecMul_transpose, hR1, smul_dotProduct,
          single_one_dotProduct, lift_last, smul_zero, zero_add, ← hN, mul_one_div_cancel hN0.ne']
    · rw [mulVec_add, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hR, one_mulVec, mulVec_smul,
        hR1]
      rw [proj_add, proj_lift]
      funext i
      simp [proj_apply_castSucc]

end Nieuwland.HigherDimensions.Simplex.Proof
