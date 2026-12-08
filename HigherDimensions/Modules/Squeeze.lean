import HigherDimensions.Modules.PlaneRotations
import HigherDimensions.Modules.Shadows
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A squeezed regular simplex fits inside the regular simplex

The unit vectors `e₀, …, e_{N-1}` of `ℝᴺ` span the regular `(N - 1)`-simplex `F` in the hyperplane
`∑ xᵢ = 1`. Squeeze `F` by the factor `1 - δ` along a unit vector `a ⊥ (1, …, 1)`: its vertices
become `eⱼ - δ aⱼ a`. **For every `0 < δ ≤ 1/2` the squeezed simplex can be turned and moved into
the relative interior of `F`** (`squeezeFits`): there are an orthogonal `U` keeping `(1, …, 1)`
and a move `t` with `∑ tᵢ = 0` such that every `U (eⱼ - δ aⱼ a) + t` has positive coordinates
(`SqueezeFits N δ`). This is the heart of the simplex's Rupert property: seen along a vertex, the
simplex's shadow is the opposite facet `F`, and seen slightly off that direction it is `F` squeezed.

The proof is by induction on `N`, from the segment `N = 2` (`squeezeFits_two`: no turn needed). For
`N = M + 1` the simplex is the pyramid over the facet `F' = conv (e₀, …, e_{M-1})` with apex `e_M`;
`h = η (-1, …, -1, M)`, `η = 1 / √(M (M + 1))`, is the unit vector along its height. Squeeze along
`a = c (a', 0) + s h`, mostly along the height (`c = η / 8`, `s = √(1 - c²)`), where `a'` comes from
the induction. Then turn the plane of `(a', 0)` and `h` by the angle that levels the squeezed base
again (`planeRot_mulVec_squeeze`): afterwards the base is `F'` squeezed along `a'` by
`δ' = 1 - κ`, `κ = √(1 - δ c² (2 - δ))`, the height is shortened by the factor
`q = (1 - δ) / κ`, and the apex is moved sideways along `(a', 0)` by about `δ c`. The induction
turns and moves the base inside `F'` (with `diag (U', 1)`, `blockOne`), with some margin `m₀`. The
move `t` then sets the base at the small height `M ζ` over the facet `x_M = 0`, `ζ ≤ m₀ / 2`, which
costs each base coordinate only `ζ`. The apex stays inside: its height `q` is below `1` by about
`δ`, which spreads over its other coordinates as about `δ / M` each, while the sideways move takes
at most `δ / (2M)` from any of them (`squeezeFits_succ`).

The margins shrink fast with `N`, but they are positive for every `N`.
-/

open Matrix

namespace Nieuwland.HigherDimensions

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An orthogonal `U` that keeps `u` keeps dot products with `u`. -/
lemma dotProduct_mulVec_of_mulVec_eq {U : Matrix ι ι ℝ} (hU : U ∈ orthogonalGroup ι ℝ)
    {u : ι → ℝ} (hu : U *ᵥ u = u) (v : ι → ℝ) : u ⬝ᵥ (U *ᵥ v) = u ⬝ᵥ v := by
  calc u ⬝ᵥ (U *ᵥ v) = (U *ᵥ u) ⬝ᵥ (U *ᵥ v) := by rw [hu]
    _ = u ⬝ᵥ v := dotProduct_mulVec_mulVec hU u v

/-- **Leveling a squeeze.** Squeeze by `δ` along the unit vector `a = c x + s y` (`x`, `y`
orthonormal, `c² + s² = 1`), `w ↦ w - δ (a · w) a`, and then turn the plane of `x` and `y` by the
angle with cosine `cf = (1 - δ c²) / κ` and sine `sf = δ c s / κ`, `κ² = 1 - δ c² (2 - δ)`. The
result squeezes along `x` alone, by `1 - κ`, and adds `(y · w) (p x + (q - 1) y)` with
`p = -δ c s (2 - δ) / κ` and `q = (1 - δ) / κ`: the squeezed `x` is turned back onto `x`. -/
lemma planeRot_mulVec_squeeze {x y a : ι → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : x ⬝ᵥ y = 0) {c s δ κ cf sf p q : ℝ} (ha : a = c • x + s • y) (hcs : c ^ 2 + s ^ 2 = 1)
    (hκ : κ ^ 2 = 1 - δ * c ^ 2 * (2 - δ)) (hκ0 : κ ≠ 0) (hcf : cf * κ = 1 - δ * c ^ 2)
    (hsf : sf * κ = δ * c * s) (hp : p * κ = -(δ * c * s * (2 - δ))) (hq : q * κ = 1 - δ)
    (w : ι → ℝ) :
    planeRot x y cf sf *ᵥ (w - (δ * (a ⬝ᵥ w)) • a) =
      w + (-(1 - κ) * (x ⬝ᵥ w) + p * (y ⬝ᵥ w)) • x + ((q - 1) * (y ⬝ᵥ w)) • y := by
  have hyx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, hxy]
  subst ha
  rw [planeRot_mulVec]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, hx,
    hy, hxy, hyx, smul_eq_mul]
  set X := x ⬝ᵥ w
  set Y := y ⬝ᵥ w
  -- the coefficients of `x` and of `y`, times `κ`
  have hα : -δ * (c * X + s * Y) * c + (cf - 1) * (X - δ * (c * X + s * Y) * c) -
      sf * (Y - δ * (c * X + s * Y) * s) = -(1 - κ) * X + p * Y := by
    refine mul_left_cancel₀ hκ0 ?_
    linear_combination (X - δ * c * (c * X + s * Y)) * hcf - (Y - δ * s * (c * X + s * Y)) * hsf
      - Y * hp + (X * δ ^ 2 * c ^ 2 + Y * δ ^ 2 * c * s) * hcs - X * hκ
  have hβ : -δ * (c * X + s * Y) * s + (cf - 1) * (Y - δ * (c * X + s * Y) * s) +
      sf * (X - δ * (c * X + s * Y) * c) = (q - 1) * Y := by
    refine mul_left_cancel₀ hκ0 ?_
    linear_combination (Y - δ * s * (c * X + s * Y)) * hcf + (X - δ * c * (c * X + s * Y)) * hsf
      - Y * hq - δ * Y * hcs
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination x i * hα + y i * hβ

end General

/-- **The squeezed facet fits** (`N` points, squeeze `δ`): an orthogonal `U` of `ℝᴺ` keeping
`(1, …, 1)`, a unit vector `a ⊥ (1, …, 1)` and a move `t` with `∑ tᵢ = 0` and every `tᵢ ≥ -δ` such
that each turned squeezed vertex `U (eⱼ - δ aⱼ a) + t` has positive coordinates. -/
def SqueezeFits (N : ℕ) (δ : ℝ) : Prop :=
  ∃ U ∈ orthogonalGroup (Fin N) ℝ, ∃ a t : Fin N → ℝ,
    U *ᵥ 1 = 1 ∧ a ⬝ᵥ a = 1 ∧ ∑ i, a i = 0 ∧ ∑ i, t i = 0 ∧ (∀ i, -δ ≤ t i) ∧
      ∀ j i, 0 < (U *ᵥ (Pi.single j 1 - (δ * a j) • a)) i + t i

/-- **The segment** `N = 2`: squeezed along `a = (1, -1) / √2`, the segment `[e₀, e₁]` keeps its
midpoint and shrinks, so it fits without a turn or a move. -/
theorem squeezeFits_two {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : SqueezeFits 2 δ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * r = 1 / 2 :=
    ⟨√(1 / 2), Real.mul_self_sqrt (by norm_num)⟩
  refine ⟨1, one_mem _, ![r, -r], 0, one_mulVec _, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two]
    linarith
  · simp [Fin.sum_univ_two]
  · simp
  · intro i
    simp
    linarith
  · intro j i
    fin_cases j <;> fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> nlinarith

section Block

variable {M : ℕ}

/-- `diag (U, 1)`: `U` on the first `M` coordinates of `ℝᴹ⁺¹`, the last coordinate kept. -/
def blockOne (U : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of <| Fin.lastCases (Pi.single (Fin.last M) 1) fun i => lift M (U i)

@[simp]
lemma blockOne_last (U : Matrix (Fin M) (Fin M) ℝ) :
    blockOne U (Fin.last M) = Pi.single (Fin.last M) 1 := by
  funext j
  simp [blockOne]

@[simp]
lemma blockOne_castSucc (U : Matrix (Fin M) (Fin M) ℝ) (i : Fin M) :
    blockOne U i.castSucc = lift M (U i) := by
  funext j
  simp [blockOne]

@[simp]
lemma blockOne_mulVec_castSucc (U : Matrix (Fin M) (Fin M) ℝ) (w : Fin (M + 1) → ℝ) (i : Fin M) :
    (blockOne U *ᵥ w) i.castSucc = (U *ᵥ Fin.init w) i := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init]

@[simp]
lemma blockOne_mulVec_last (U : Matrix (Fin M) (Fin M) ℝ) (w : Fin (M + 1) → ℝ) :
    (blockOne U *ᵥ w) (Fin.last M) = w (Fin.last M) := by
  simp [mulVec]

/-- `diag (U, 1)` is orthogonal with `U`. -/
theorem blockOne_mem_orthogonalGroup {U : Matrix (Fin M) (Fin M) ℝ}
    (hU : U ∈ orthogonalGroup (Fin M) ℝ) : blockOne U ∈ orthogonalGroup (Fin (M + 1)) ℝ := by
  rw [mem_orthogonalGroup_iff_dotProduct] at hU ⊢
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [(Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last i).ne]
    | cast j =>
      have := hU i j
      simp only [blockOne_castSucc, Fin.castSucc_inj]
      rw [← this]
      simp [dotProduct, Fin.sum_univ_castSucc]

lemma init_single_castSucc (j : Fin M) :
    Fin.init (Pi.single j.castSucc (1 : ℝ) : Fin (M + 1) → ℝ) = Pi.single j 1 := by
  funext k
  simp [Fin.init, Pi.single_apply, Fin.castSucc_inj]

lemma init_single_last : Fin.init (Pi.single (Fin.last M) (1 : ℝ) : Fin (M + 1) → ℝ) = 0 := by
  funext k
  simp [Fin.init, (Fin.castSucc_lt_last k).ne]

end Block

section Numbers

/-! The numbers of one step of the induction, and the inequalities between them. -/

/-- `η = 1 / √(m (m + 1))` for `m ≥ 2`. -/
lemma eta_bounds {m η : ℝ} (hm : 2 ≤ m) (hη0 : 0 < η) (hη2 : η ^ 2 * (m * (m + 1)) = 1) :
    η ≤ 1 / 2 ∧ m * η ^ 2 ≤ 1 ∧ η ^ 2 ≤ (m + 1) * η ^ 2 ∧ (m + 1) * η ^ 2 ≤ 1 / 2 ∧
      η ^ 2 ≤ 1 / 6 := by
  have h6 : η ^ 2 * 6 ≤ 1 := by
    have : η ^ 2 * 6 ≤ η ^ 2 * (m * (m + 1)) := by gcongr; nlinarith
    linarith
  have hη2' : 0 ≤ η ^ 2 := sq_nonneg η
  refine ⟨(sq_le_sq₀ hη0.le (by norm_num)).mp (by linarith), ?_, ?_, ?_, by linarith⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- The leveling turn's `κ = √(1 - δ c² (2 - δ))` for `0 < δ ≤ 1/2` and `0 < c ≤ 1/16`. -/
lemma exists_kappa {δ c : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hc0 : 0 < c) (hc1 : c ≤ 1 / 16) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ ^ 2 = 1 - δ * c ^ 2 * (2 - δ) ∧
      1 / 2 ≤ κ ∧ κ < 1 ∧ 1 - κ ≤ δ * c ^ 2 * (2 - δ) ∧ 1 - δ ≤ κ := by
  have hx0 : 0 < δ * c ^ 2 * (2 - δ) := by
    have : 0 < 2 - δ := by linarith
    positivity
  have hx1 : δ * c ^ 2 * (2 - δ) ≤ 1 / 128 := by
    have h1 : δ * (2 - δ) ≤ 1 := by nlinarith
    have h2 : c ^ 2 ≤ 1 / 256 := by nlinarith
    calc δ * c ^ 2 * (2 - δ) = δ * (2 - δ) * c ^ 2 := by ring
      _ ≤ 1 * (1 / 256) := mul_le_mul h1 h2 (sq_nonneg c) zero_le_one
      _ ≤ 1 / 128 := by norm_num
  obtain ⟨κ, hκ0, hκ2⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ κ ^ 2 = 1 - δ * c ^ 2 * (2 - δ) :=
    ⟨√(1 - δ * c ^ 2 * (2 - δ)), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  refine ⟨κ, hκ0, hκ2, ?_⟩
  have hκ1 : κ < 1 := (sq_lt_sq₀ hκ0 zero_le_one).mp (by rw [hκ2]; linarith)
  refine ⟨(sq_le_sq₀ (by norm_num) hκ0).mp (by rw [hκ2]; linarith), hκ1, ?_, ?_⟩
  · nlinarith [mul_nonneg hκ0 (sub_nonneg.mpr hκ1.le)]
  · refine (sq_le_sq₀ (by linarith) hκ0).mp ?_
    rw [hκ2]
    nlinarith [mul_nonneg (mul_nonneg hδ.le (show 0 ≤ 2 - δ by linarith))
      (show 0 ≤ 1 - c ^ 2 by nlinarith)]

/-- `q = (1 - δ) / κ`: `q ≤ 1`, `q ≥ 1 - δ` and `1 - q ≥ δ - x` for `1 - x ≤ κ ≤ 1`. -/
lemma q_bounds {δ κ q x : ℝ} (hδ2 : δ ≤ 1 / 2) (hκpos : 0 < κ) (hκ1 : κ ≤ 1) (hδκ : 1 - δ ≤ κ)
    (hκx : 1 - κ ≤ x) (hq : q * κ = 1 - δ) : q ≤ 1 ∧ 1 - δ ≤ q ∧ δ - x ≤ 1 - q := by
  have hq1 : q ≤ 1 := le_of_mul_le_mul_right (by linarith : q * κ ≤ 1 * κ) hκpos
  have hq0 : 0 ≤ q := le_of_mul_le_mul_right (by linarith : 0 * κ ≤ q * κ) hκpos
  refine ⟨hq1, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hκ1 hq0]
  · nlinarith [mul_le_mul_of_nonneg_left hκ1 (sub_nonneg.mpr hq1)]

/-- `p = -δ c s (2 - δ) / κ`: `-4 δ c ≤ p ≤ 0` for `κ ≥ 1/2`. -/
lemma p_bounds {δ c s κ p : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hc0 : 0 < c) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hκh : 1 / 2 ≤ κ) (hp : p * κ = -(δ * c * s * (2 - δ))) :
    -(4 * δ * c) ≤ p ∧ p ≤ 0 := by
  have hdc : 0 ≤ δ * c := by positivity
  have hs2 : s * (2 - δ) ≤ 2 := by nlinarith
  have hs2' : 0 ≤ s * (2 - δ) := mul_nonneg hs0 (by linarith)
  have hp0 : p ≤ 0 := le_of_mul_le_mul_right
    (by nlinarith [mul_nonneg hdc hs2'] : p * κ ≤ 0 * κ) (by linarith)
  refine ⟨?_, hp0⟩
  nlinarith [mul_le_mul_of_nonneg_left hκh (neg_nonneg.mpr hp0), mul_le_mul_of_nonneg_left hs2 hdc]

/-- A product with a coordinate `w ∈ [-1, 1]`: `p w ≥ -4 δ c` for `-4 δ c ≤ p ≤ 0`. -/
lemma mul_ge_of_bounds {δ c p w : ℝ} (hp4 : -(4 * δ * c) ≤ p) (hp0 : p ≤ 0) (hw : |w| ≤ 1) :
    -(4 * δ * c) ≤ p * w := by
  have := abs_le.mp hw
  nlinarith

end Numbers

/-- **One step of the induction**, from `M ≥ 2` points to `M + 1`. -/
theorem squeezeFits_succ {M : ℕ} (hM : 2 ≤ M) (ih : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → SqueezeFits M δ)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : SqueezeFits (M + 1) δ := by
  have : NeZero M := ⟨by omega⟩
  /- The numbers: `η = 1 / √(M (M + 1))`, `c = η / 8`, `s = √(1 - c²)`,
  `κ = √(1 - δ c² (2 - δ))`, the base's squeeze `δ' = 1 - κ`, the leveling turn's cosine `cf` and
  sine `sf`, and the coefficients `p`, `q` of the leveled squeeze. -/
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  set m : ℝ := (M : ℝ) with hm_def
  obtain ⟨η, hη0, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ^ 2 * (m * (m + 1)) = 1 := by
    refine ⟨1 / √(m * (m + 1)), by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity), one_pow, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨hη1, hmη, hηg, hg2, hη6⟩ := eta_bounds hm hη0 hη2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = η / 8 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 / 16 := by rw [hc]; linarith
  have hcc : c ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hc0.le hc1 2
    norm_num at this
    linarith
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 1 - c ^ 2 :=
    ⟨√(1 - c ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
  have hs1 : s ≤ 1 := (sq_le_sq₀ hs0 zero_le_one).mp (by rw [hs2, one_pow]; linarith [sq_nonneg c])
  obtain ⟨κ, hκ0, hκ2, hκh, hκ1, hκx, hδκ⟩ := exists_kappa hδ hδ2 hc0 hc1
  have hκpos : 0 < κ := by linarith
  have hx1 : δ * c ^ 2 * (2 - δ) ≤ δ * ((m + 1) * η ^ 2) / 32 := by
    have h1 : δ * c ^ 2 * (2 - δ) ≤ 2 * δ * c ^ 2 := by
      nlinarith only [mul_nonneg (mul_nonneg hδ.le hδ.le) (sq_nonneg c)]
    have h2 : δ * η ^ 2 ≤ δ * ((m + 1) * η ^ 2) := mul_le_mul_of_nonneg_left hηg hδ.le
    rw [hc] at h1 ⊢
    linarith
  obtain ⟨cf, hcf⟩ : ∃ cf : ℝ, cf * κ = 1 - δ * c ^ 2 := ⟨_, div_mul_cancel₀ _ hκpos.ne'⟩
  obtain ⟨sf, hsf⟩ : ∃ sf : ℝ, sf * κ = δ * c * s := ⟨_, div_mul_cancel₀ _ hκpos.ne'⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p * κ = -(δ * c * s * (2 - δ)) := ⟨_, div_mul_cancel₀ _ hκpos.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q * κ = 1 - δ := ⟨_, div_mul_cancel₀ _ hκpos.ne'⟩
  have hcfsf : cf ^ 2 + sf ^ 2 = 1 := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hκpos.ne') ?_
    linear_combination (cf * κ + (1 - δ * c ^ 2)) * hcf + (sf * κ + δ * c * s) * hsf +
      δ ^ 2 * c ^ 2 * hcs - hκ2
  obtain ⟨hq1, hqδ, hqx⟩ := q_bounds hδ2 hκpos hκ1.le hδκ hκx hq
  obtain ⟨hp4, hp0⟩ := p_bounds hδ hδ2 hc0 hs0 hs1 hκh hp
  -- the induction: the base `F'` squeezed by `δ' = 1 - κ` fits, with some margin `m₀`
  obtain ⟨U₁, hU₁, a₁, t₁, hU₁1, ha₁, ha₁s, ht₁s, ht₁, hpos⟩ :=
    ih (1 - κ) (by linarith) (by linarith)
  obtain ⟨m₀, hm₀, hle⟩ : ∃ m₀ > 0,
      ∀ j i, m₀ ≤ (U₁ *ᵥ (Pi.single j 1 - ((1 - κ) * a₁ j) • a₁)) i + t₁ i := by
    obtain ⟨p, -, hp⟩ := Finset.univ.exists_min_image
      (fun p : Fin M × Fin M => (U₁ *ᵥ (Pi.single p.1 1 - ((1 - κ) * a₁ p.1) • a₁)) p.2 + t₁ p.2)
      Finset.univ_nonempty
    exact ⟨_, hpos p.1 p.2, fun j i => hp (j, i) (Finset.mem_univ _)⟩
  obtain ⟨ζ, hζ0, hζm, hζδ⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ m₀ / 2 ∧ ζ ≤ (1 - κ) / 2 :=
    ⟨min m₀ (1 - κ) / 2, div_pos (lt_min hm₀ (by linarith)) two_pos,
      by have := min_le_left m₀ (1 - κ); linarith, by have := min_le_right m₀ (1 - κ); linarith⟩
  -- `b = U₁ a₁`, a unit vector with `∑ bᵢ = 0`
  set b := U₁ *ᵥ a₁ with hb
  have hb1 : ∀ i, |b i| ≤ 1 :=
    abs_le_one_of_dotProduct_self_eq_one (by rw [hb, dotProduct_mulVec_mulVec hU₁, ha₁])
  have hbs : ∑ i, b i = 0 := by
    rw [← one_dotProduct, hb, dotProduct_mulVec_of_mulVec_eq hU₁ hU₁1, one_dotProduct, ha₁s]
  -- the vectors: `(a₁, 0)` and the height direction `h`; the squeeze direction `a`
  obtain ⟨ae, haec, hael⟩ : ∃ ae : Fin (M + 1) → ℝ,
      (∀ i : Fin M, ae i.castSucc = a₁ i) ∧ ae (Fin.last M) = 0 :=
    ⟨lift M a₁, lift_castSucc a₁, lift_last a₁⟩
  obtain ⟨h, hhc, hhl⟩ : ∃ h : Fin (M + 1) → ℝ,
      (∀ i : Fin M, h i.castSucc = -η) ∧ h (Fin.last M) = m * η :=
    ⟨Fin.snoc (fun _ => -η) (m * η), fun i => by simp, by simp⟩
  have hae : ae ⬝ᵥ ae = 1 := by
    simp only [dotProduct, Fin.sum_univ_castSucc, haec, hael, mul_zero, add_zero]
    exact ha₁
  have hh : h ⬝ᵥ h = 1 := by
    simp only [dotProduct, Fin.sum_univ_castSucc, hhc, hhl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linear_combination hη2
  have haeh : ae ⬝ᵥ h = 0 := by
    simp only [dotProduct, Fin.sum_univ_castSucc, haec, hael, hhc, zero_mul, add_zero,
      ← Finset.sum_mul, ha₁s]
  have hae1 : ae ⬝ᵥ 1 = 0 := by
    simp only [dotProduct_one, Fin.sum_univ_castSucc, haec, hael, add_zero, ha₁s]
  have hh1 : h ⬝ᵥ 1 = 0 := by
    simp only [dotProduct_one, Fin.sum_univ_castSucc, hhc, hhl, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨a, ha⟩ : ∃ a : Fin (M + 1) → ℝ, a = c • ae + s • h := ⟨_, rfl⟩
  -- the move `t`
  obtain ⟨t, htc, htl⟩ : ∃ t : Fin (M + 1) → ℝ,
      (∀ i : Fin M, t i.castSucc = t₁ i + η * p * b i + (1 - q) * η ^ 2 - ζ) ∧
        t (Fin.last M) = -((1 - q) * m * η ^ 2) + m * ζ :=
    ⟨Fin.snoc (fun i => t₁ i + η * p * b i + (1 - q) * η ^ 2 - ζ) (-((1 - q) * m * η ^ 2) + m * ζ),
      fun i => by simp, by simp⟩
  -- the turn `U = diag (U₁, 1) R`, `R` the leveling turn of the plane of `(a₁, 0)` and `h`
  have hcol : ∀ j, (blockOne U₁ * planeRot ae h cf sf) *ᵥ (Pi.single j 1 - (δ * a j) • a) =
      blockOne U₁ *ᵥ Pi.single j 1 + (-(1 - κ) * ae j + p * h j) • (blockOne U₁ *ᵥ ae) +
        ((q - 1) * h j) • (blockOne U₁ *ᵥ h) := by
    intro j
    rw [← mulVec_mulVec, ← dotProduct_single_one a j,
      planeRot_mulVec_squeeze hae hh haeh ha hcs hκ2 hκpos.ne' hcf hsf hp hq,
      dotProduct_single_one, dotProduct_single_one, mulVec_add, mulVec_add, mulVec_smul,
      mulVec_smul]
  have hinit_ae : Fin.init ae = a₁ := funext haec
  have hinit_h : Fin.init h = (-η) • (1 : Fin M → ℝ) := by
    funext i
    simp [Fin.init, hhc]
  have hU₁h : U₁ *ᵥ ((-η) • (1 : Fin M → ℝ)) = (-η) • 1 := by rw [mulVec_smul, hU₁1]
  refine ⟨blockOne U₁ * planeRot ae h cf sf, mul_mem (blockOne_mem_orthogonalGroup hU₁)
    (planeRot_mem_orthogonalGroup hae hh haeh hcfsf), a, t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `U (1, …, 1) = (1, …, 1)`
    rw [← mulVec_mulVec, planeRot_mulVec, hae1, hh1]
    simp only [mul_zero, sub_zero, add_zero, zero_smul]
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      rw [blockOne_mulVec_castSucc]
      have : Fin.init (1 : Fin (M + 1) → ℝ) = 1 := rfl
      rw [this, hU₁1]
      rfl
  · -- `a` is a unit vector
    rw [ha]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, hae, hh, haeh,
      dotProduct_comm h ae, smul_eq_mul]
    linear_combination hcs
  · -- `a ⊥ (1, …, 1)`
    rw [← dotProduct_one, ha, add_dotProduct, smul_dotProduct, smul_dotProduct, hae1, hh1]
    simp
  · -- `∑ tᵢ = 0`
    rw [Fin.sum_univ_castSucc]
    simp only [htc, htl, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hbs,
      ht₁s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · -- `t ≥ -δ`
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [htl]
      have h1 : (1 - q) * (m * η ^ 2) ≤ δ * (m * η ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : δ * (m * η ^ 2) ≤ δ * 1 := mul_le_mul_of_nonneg_left hmη hδ.le
      have h3 : 0 ≤ m * ζ := by positivity
      linarith
    | cast i =>
      rw [htc]
      have h1 : -(4 * δ * c) * η ≤ p * b i * η :=
        mul_le_mul_of_nonneg_right (mul_ge_of_bounds hp4 hp0 (hb1 i)) hη0.le
      have h2 : 0 ≤ (1 - q) * η ^ 2 := mul_nonneg (by linarith) (sq_nonneg η)
      have h3 := ht₁ i
      have h4 : δ * η ^ 2 ≤ δ * (1 / 6) := mul_le_mul_of_nonneg_left hη6 hδ.le
      have h5 : δ * ((m + 1) * η ^ 2) ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hg2 hδ.le
      rw [hc] at h1
      linarith only [h1, h2, h3, h4, h5, hζδ, hκx, hx1, hδ]
  · -- every coordinate of every turned squeezed vertex is positive
    intro j i
    rw [hcol j]
    have hx0 : 0 ≤ δ * c ^ 2 * (2 - δ) := mul_nonneg (by positivity) (by linarith)
    have hmζ : 0 < m * ζ := by positivity
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last =>
        -- the apex's last coordinate: `q + m ζ`
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, blockOne_mulVec_last, hael, hhl, htl,
          Pi.single_eq_same]
        have e : (1 - q) * (η ^ 2 * (m * (m + 1))) = 1 - q := by rw [hη2, mul_one]
        linarith only [e, hmζ, hqδ, hδ2]
      | cast i =>
        -- the apex's other coordinates: the height shrank by about `δ`, the tilt is small
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, blockOne_mulVec_castSucc, hinit_ae,
          hinit_h, hael, hhl, htc, ← hb, init_single_last, mulVec_zero, hU₁h, Pi.zero_apply,
          Pi.one_apply]
        have h1 : (m + 1) * η * -(4 * δ * c) ≤ (m + 1) * η * (p * b i) :=
          mul_le_mul_of_nonneg_left (mul_ge_of_bounds hp4 hp0 (hb1 i)) (by positivity)
        have h2 : (δ - δ * c ^ 2 * (2 - δ)) * ((m + 1) * η ^ 2) ≤ (1 - q) * ((m + 1) * η ^ 2) :=
          mul_le_mul_of_nonneg_right hqx (by positivity)
        have h3 : δ * c ^ 2 * (2 - δ) * ((m + 1) * η ^ 2) ≤ δ * c ^ 2 * (2 - δ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hg2 hx0
        have h4 : 0 < δ * ((m + 1) * η ^ 2) := by positivity
        rw [hc] at h1
        linarith only [h1, h2, h3, h4, hx1, hκx, ht₁ i, hζδ]
    | cast j =>
      induction i using Fin.lastCases with
      | last =>
        -- a base vertex's last coordinate: `m ζ`
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, blockOne_mulVec_last, haec, hhc,
          hael, hhl, htl, Pi.single_apply, (Fin.castSucc_lt_last j).ne', ↓reduceIte]
        linarith only [hmζ]
      | cast i =>
        -- a base vertex's other coordinates: the induction's, less `ζ`
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, blockOne_mulVec_castSucc, hinit_ae,
          hinit_h, haec, hhc, htc, ← hb, init_single_castSucc, hU₁h, Pi.one_apply]
        have h1 := hle j i
        simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hb] at h1
        linarith only [h1, hζm, hm₀]

/-- **A squeezed regular simplex fits inside the regular simplex**: `SqueezeFits N δ` for every
`N ≥ 2` and `0 < δ ≤ 1/2`, by induction from the segment (`squeezeFits_two`, `squeezeFits_succ`). -/
theorem squeezeFits (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : SqueezeFits (n + 2) δ := by
  induction n generalizing δ with
  | zero => exact squeezeFits_two hδ hδ2
  | succ n ih => exact squeezeFits_succ (by omega) (fun _ h1 h2 => ih h1 h2) hδ hδ2

end Nieuwland.HigherDimensions
