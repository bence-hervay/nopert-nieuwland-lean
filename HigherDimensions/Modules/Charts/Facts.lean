import HigherDimensions.Modules.Charts.Maps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring

/-!
# Facts about the charts: domains, radii, the chamber, the polar point

- `ChartData.inDomain_*`: every chart's domain as explicit real bounds;
- `ChartData.radiiPos_of_w_ne_zero`: on the domain, `w ≠ 0` makes every radius variable positive
  (each is `≥ 0` on the domain and divides `s = |w|∞`);
- `ChartData.Valid.sum_lam_mul`: `mᵢ = Σₖ lam m k * rays k i`; the chamber is a cone
  (`smul_mem_chamber_iff`), and its section `m₀ = 1` lies in the polar range
  (`Valid.polar_bounds`);
- `ChartData.exists_polarPoint`: every `(m, w)` with `m` in the chamber, `m₀ = 1` and
  `0 < |w|∞ ≤ 1` is the image of a point of a polar chart's domain.
-/

namespace Nieuwland.HigherDimensions.Charts

/-! ## Dyadic values -/

@[simp] theorem dy_toRat (n : ℤ) (k : ℕ) : ((dy n k).toRat : ℝ) = n / 2 ^ k := by
  have h : (dy n k).toRat = (n : ℚ) / 2 ^ k := by
    rw [dy, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [h, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat]

@[simp] theorem dyadic_toRat_zero : ((0 : Dyadic).toRat : ℝ) = 0 := by
  rw [Dyadic.toRat_zero, Rat.cast_zero]

@[simp] theorem dyadic_toRat_natCast (n : ℕ) : ((n : Dyadic).toRat : ℝ) = n := by
  rw [Dyadic.toRat_natCast, Rat.cast_natCast]

@[simp] theorem dyadic_toRat_one : ((1 : Dyadic).toRat : ℝ) = 1 := by
  have : (1 : Dyadic) = ((1 : ℕ) : Dyadic) := rfl
  rw [this, dyadic_toRat_natCast, Nat.cast_one]

@[simp] theorem dyadic_toRat_four : ((4 : Dyadic).toRat : ℝ) = 4 := by
  have : (4 : Dyadic) = ((4 : ℕ) : Dyadic) := rfl
  rw [this, dyadic_toRat_natCast, Nat.cast_ofNat]

@[simp] theorem dyadic_toRat_neg (x : Dyadic) : ((-x).toRat : ℝ) = -(x.toRat : ℝ) := by
  rw [Dyadic.toRat_neg, Rat.cast_neg]

@[simp] theorem dyadic_toRat_add (x y : Dyadic) : ((x + y).toRat : ℝ) = x.toRat + y.toRat := by
  rw [Dyadic.toRat_add, Rat.cast_add]

@[simp] theorem dyadic_toRat_sub (x y : Dyadic) : ((x - y).toRat : ℝ) = x.toRat - y.toRat := by
  rw [Dyadic.toRat_sub, Rat.cast_sub]

@[simp] theorem dyadic_toRat_mul (x y : Dyadic) : ((x * y).toRat : ℝ) = x.toRat * y.toRat := by
  rw [Dyadic.toRat_mul, Rat.cast_mul]

@[simp] theorem spotRho_toRat : (spotRho.toRat : ℝ) = 1 / 32 := by
  rw [spotRho, dy_toRat]; norm_num

@[simp] theorem cuspRho_toRat : (cuspRho.toRat : ℝ) = 1 / 16 := by
  rw [cuspRho, dy_toRat]; norm_num

/-! ## Domains -/

namespace ChartData

variable (D : ChartData) {z : ChartPoint}

theorem inDomain_iff {k : ChartKind} :
    D.InDomain k z ↔ ∀ i, ((D.domain k i).1.toRat : ℝ) ≤ z i ∧ z i ≤ ((D.domain k i).2.toRat : ℝ) :=
  Iff.rfl

theorem inDomain_polar {f : Fin 6} : D.InDomain (.polar f) z ↔
    (0 ≤ z 0 ∧ z 0 ≤ D.polarRange 0 / 8) ∧ (0 ≤ z 1 ∧ z 1 ≤ D.polarRange 1 / 8) ∧
    (0 ≤ z 2 ∧ z 2 ≤ D.polarRange 2 / 8) ∧ (0 ≤ z 3 ∧ z 3 ≤ 1) ∧ (-1 ≤ z 4 ∧ z 4 ≤ 1) ∧
    (-1 ≤ z 5 ∧ z 5 ≤ 1) := by
  simp [InDomain, Fin.forall_fin_succ, domain]; norm_num

theorem inDomain_edge_near {e f : Fin 6} : D.InDomain (.edge e f .near) z ↔
    (1 / 32 ≤ z 0 ∧ z 0 ≤ 31 / 32) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1 / 16) ∧ (0 ≤ z 2 ∧ z 2 ≤ 1) ∧
    (0 ≤ z 3 ∧ z 3 ≤ 4) ∧ (-1 ≤ z 4 ∧ z 4 ≤ 1) ∧ (-1 ≤ z 5 ∧ z 5 ≤ 1) := by
  simp [InDomain, Fin.forall_fin_succ, domain]; norm_num

theorem inDomain_edge_far {e f : Fin 6} : D.InDomain (.edge e f .far) z ↔
    (1 / 32 ≤ z 0 ∧ z 0 ≤ 31 / 32) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1) ∧ (0 ≤ z 2 ∧ z 2 ≤ 1) ∧
    (0 ≤ z 3 ∧ z 3 ≤ 1 / 4) ∧ (-1 ≤ z 4 ∧ z 4 ≤ 1) ∧ (-1 ≤ z 5 ∧ z 5 ≤ 1) := by
  simp [InDomain, Fin.forall_fin_succ, domain]; norm_num

theorem inDomain_ray_near {r : Fin 4} {e f : Fin 6} : D.InDomain (.ray r e f .near) z ↔
    (0 ≤ z 0 ∧ z 0 ≤ 1 / 8) ∧ (0 ≤ z 1 ∧ z 1 ≤ 3 / 4) ∧ (0 ≤ z 2 ∧ z 2 ≤ 1) ∧
    (0 ≤ z 3 ∧ z 3 ≤ 4) ∧ (-1 ≤ z 4 ∧ z 4 ≤ 1) ∧ (-1 ≤ z 5 ∧ z 5 ≤ 1) := by
  simp [InDomain, Fin.forall_fin_succ, domain]; norm_num

theorem inDomain_ray_far {r : Fin 4} {e f : Fin 6} : D.InDomain (.ray r e f .far) z ↔
    (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (0 ≤ z 1 ∧ z 1 ≤ 3 / 4) ∧ (0 ≤ z 2 ∧ z 2 ≤ 1) ∧
    (0 ≤ z 3 ∧ z 3 ≤ 1 / 4) ∧ (-1 ≤ z 4 ∧ z 4 ≤ 1) ∧ (-1 ≤ z 5 ∧ z 5 ≤ 1) := by
  simp [InDomain, Fin.forall_fin_succ, domain]; norm_num

theorem inDomain_ray_cornerNear {r : Fin 4} {e f : Fin 6} :
    D.InDomain (.ray r e f .cornerNear) z ↔
    (0 ≤ z 0 ∧ z 0 ≤ 1 / 8) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1 / 4) ∧ (0 ≤ z 2 ∧ z 2 ≤ 1) ∧
    (0 ≤ z 3 ∧ z 3 ≤ 4) ∧ (-1 ≤ z 4 ∧ z 4 ≤ 1) ∧ (-1 ≤ z 5 ∧ z 5 ≤ 1) := by
  simp [InDomain, Fin.forall_fin_succ, domain]; norm_num

theorem inDomain_ray_cornerMid {r : Fin 4} {e f : Fin 6} :
    D.InDomain (.ray r e f .cornerMid) z ↔
    (0 ≤ z 0 ∧ z 0 ≤ 1 / 8) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1 / 4) ∧ (0 ≤ z 2 ∧ z 2 ≤ 1) ∧
    (0 ≤ z 3 ∧ z 3 ≤ 1) ∧ (-1 ≤ z 4 ∧ z 4 ≤ 1) ∧ (-1 ≤ z 5 ∧ z 5 ≤ 1) := by
  simp [InDomain, Fin.forall_fin_succ, domain]; norm_num

theorem inDomain_ray_spot {r : Fin 4} {e f : Fin 6} {dir : Fin 8} {sigma : ℕ} :
    D.InDomain (.ray r e f (.spot dir sigma)) z ↔ ∀ i,
      if i = (spotDirs dir).1 then 0 ≤ z i ∧ z i ≤ 1 / 32
      else if i.val ≤ 2 then 0 ≤ z i ∧ z i ≤ 1 else -1 ≤ z i ∧ z i ≤ 1 := by
  refine forall_congr' fun i => ?_
  simp only [domain]
  split_ifs <;> simp

theorem inDomain_ray_cusp {r : Fin 4} {e f : Fin 6} {dir c : Fin 4} :
    D.InDomain (.ray r e f (.cusp dir c)) z ↔ ∀ i,
      if i = cuspDirs dir then 0 ≤ z i ∧ z i ≤ 1 / 16 else 0 ≤ z i ∧ z i ≤ 1 := by
  refine forall_congr' fun i => ?_
  simp only [domain]
  split_ifs <;> simp

/-- Every radius variable starts at `0` in the domain. -/
theorem domain_radius_lo {k : ChartKind} {i : Fin 6} (hi : i ∈ k.radius) :
    (D.domain k i).1 = 0 := by
  rcases k with f | ⟨e, f, _ | _⟩ | ⟨r, e, f, _ | _ | _ | _ | ⟨dir, sigma⟩ | ⟨dir, c⟩⟩ <;>
    (try fin_cases dir) <;> fin_cases i <;>
    simp_all [ChartKind.radius, domain, spotDirs, cuspDirs]

end ChartData

/-! ## Radii -/

theorem faceDir_axis (f : Fin 6) (v₁ v₂ : ℝ) : faceDir f v₁ v₂ (faceAxis f) = faceSign f := by
  simp [faceDir]

theorem faceSign_ne_zero (f : Fin 6) : (faceSign f : ℝ) ≠ 0 := by
  unfold faceSign
  split_ifs <;> norm_num

/-- `w = s c(v)` vanishes exactly where `s` does (`c(v)` has a coordinate `±1`). -/
theorem ChartKind.w_ne_zero_iff (k : ChartKind) (z : ChartPoint) : k.w z ≠ 0 ↔ k.s z ≠ 0 := by
  constructor
  · intro h hs
    exact h (funext fun i => by simp [ChartKind.w, faceW, hs])
  · intro hs h
    have h' := congrFun h (faceAxis k.face)
    simp only [ChartKind.w, faceW, Pi.smul_apply, faceDir_axis, smul_eq_mul, Pi.zero_apply] at h'
    exact hs ((mul_eq_zero.mp h').resolve_right (faceSign_ne_zero _))

/-- A radius variable at `0` makes `s = 0`. -/
theorem ChartKind.s_eq_zero_of_radius {k : ChartKind} {z : ChartPoint} {i : Fin 6}
    (hi : i ∈ k.radius) (hz : z i = 0) : k.s z = 0 := by
  rcases k with f | ⟨e, f, _ | _⟩ | ⟨r, e, f, _ | _ | _ | _ | ⟨dir, sigma⟩ | ⟨dir, c⟩⟩ <;>
    (try fin_cases dir) <;> fin_cases i <;>
    simp_all [ChartKind.radius, ChartKind.s, spotSubs, cuspSubs, spotDirs, cuspDirs]

/-- **Radii are positive where `w ≠ 0`**: on the domain every radius variable is `≥ 0` and divides
`s = |w|∞`. -/
theorem ChartData.radiiPos_of_w_ne_zero (D : ChartData) {k : ChartKind} {z : ChartPoint}
    (hz : D.InDomain k z) (hw : k.w z ≠ 0) : k.RadiiPos z := by
  intro i hi
  have h0 := (hz i).1
  rw [D.domain_radius_lo hi, dyadic_toRat_zero] at h0
  exact lt_of_le_of_ne h0 fun h => (k.w_ne_zero_iff z).mp hw (k.s_eq_zero_of_radius hi h.symm)

/-! ## The chamber -/

namespace ChartData

variable (D : ChartData)

theorem lam_smul (t : ℝ) (m : Fin 4 → ℝ) (k : Fin 4) : D.lam (t • m) k = t * D.lam m k := by
  simp only [lam, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The chamber is a cone. -/
theorem smul_mem_chamber_iff {t : ℝ} (ht : 0 < t) {m : Fin 4 → ℝ} :
    t • m ∈ D.chamber ↔ m ∈ D.chamber := by
  change (∀ k, 0 ≤ D.lam (t • m) k) ↔ ∀ k, 0 ≤ D.lam m k
  simp only [lam_smul]
  exact forall_congr' fun k => by rw [mul_nonneg_iff_of_pos_left ht]

variable {D}

/-- `m` is the combination of the rays with its weights: `mᵢ = Σₖ lam m k * rays k i`. -/
theorem Valid.sum_lam_mul (hD : D.Valid) (m : Fin 4 → ℝ) (i : Fin 4) :
    ∑ k, D.lam m k * D.rays k i = m i := by
  have h (j : Fin 4) : ∑ k, (D.weights k j : ℝ) * m j * D.rays k i = if i = j then m j else 0 := by
    have hij := congrArg (Int.cast : ℤ → ℝ) (hD.inverse i j)
    push_cast at hij
    have : ∑ k, (D.weights k j : ℝ) * m j * D.rays k i =
        (∑ k, (D.rays k i : ℝ) * D.weights k j) * m j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hij]
    split_ifs <;> simp
  simp only [lam, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The chamber's section `m₀ = 1` lies in the polar chart's range. -/
theorem Valid.polar_bounds (hD : D.Valid) {m : Fin 4 → ℝ} (hm : m ∈ D.chamber) (hm0 : m 0 = 1)
    (i : Fin 3) : 0 ≤ m i.succ ∧ m i.succ ≤ D.polarRange i / 8 := by
  have h0 := hD.sum_lam_mul m 0
  have hi := hD.sum_lam_mul m i.succ
  rw [hm0] at h0
  constructor
  · rw [← hi]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (hm k) ?_
    exact_mod_cast (hD.polar k i).1
  · have : 8 * m i.succ ≤ D.polarRange i * 1 := by
      rw [← hi, ← h0, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : (8 * D.rays k i.succ : ℝ) ≤ (D.polarRange i : ℝ) * D.rays k 0 := by
        exact_mod_cast (hD.polar k i).2
      nlinarith [hm k]
    linarith

end ChartData

/-! ## The faces of the cube and the polar point -/

theorem faceOther_ne : ∀ f : Fin 6, faceOther f 0 ≠ faceAxis f ∧ faceOther f 1 ≠ faceAxis f ∧
    faceOther f 1 ≠ faceOther f 0 := by decide

theorem eq_face_or : ∀ (f : Fin 6) (i : Fin 3), i = faceAxis f ∨ i = faceOther f 0 ∨
    i = faceOther f 1 := by decide

theorem exists_face : ∀ (a : Fin 3) (b : Bool), ∃ f : Fin 6, faceAxis f = a ∧
    faceSign f = if b then 1 else -1 := by decide

/-- On face `f`, `w = s c(v)` with `s = |w_a|` (`a = faceAxis f`, `w_a` of sign `faceSign f`) and
`v = (w_{faceOther f 0}, w_{faceOther f 1}) / s`. -/
theorem faceW_eq {f : Fin 6} {w : Fin 3 → ℝ} (hs : 0 < |w (faceAxis f)|)
    (hsign : w (faceAxis f) = faceSign f * |w (faceAxis f)|) :
    faceW f |w (faceAxis f)| (w (faceOther f 0) / |w (faceAxis f)|)
      (w (faceOther f 1) / |w (faceAxis f)|) = w := by
  obtain ⟨h0, h1, h10⟩ := faceOther_ne f
  funext i
  rcases eq_face_or f i with rfl | rfl | rfl
  · simp only [faceW, faceDir, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
    linarith [hsign]
  · simp only [faceW, faceDir, Pi.smul_apply, smul_eq_mul, h0, ↓reduceIte]
    field_simp
  · simp only [faceW, faceDir, Pi.smul_apply, smul_eq_mul, h1, h10, ↓reduceIte]
    field_simp

/-- **The polar point.** Every `(m, w)` with `m` in the chamber, `m₀ = 1`, `|wᵢ| ≤ 1` and `w ≠ 0` is
the image of a point of a polar chart's domain: `(a, b, c) = (m₁, m₂, m₃)`, the face of a largest
`|wᵢ|`, `s = |w|∞`, `v` the other two coordinates over `s`. -/
theorem ChartData.exists_polarPoint {D : ChartData} (hD : D.Valid) {m : Fin 4 → ℝ}
    (hm : m ∈ D.chamber) (hm0 : m 0 = 1) {w : Fin 3 → ℝ} (hw : ∀ i, |w i| ≤ 1) (hw0 : w ≠ 0) :
    ∃ f z, D.InDomain (.polar f) z ∧ D.m (.polar f) z = m ∧ (ChartKind.polar f).w z = w := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun i => |w i|
  obtain ⟨f, hfa, hfs⟩ := exists_face a (decide (0 ≤ w a))
  subst hfa
  have hs : 0 < |w (faceAxis f)| := by
    by_contra h
    refine hw0 (funext fun i => ?_)
    have : |w i| ≤ |w (faceAxis f)| := ha i
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have hsign : w (faceAxis f) = faceSign f * |w (faceAxis f)| := by
    rw [hfs]
    by_cases h : 0 ≤ w (faceAxis f)
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have hv (j : Fin 2) : -1 ≤ w (faceOther f j) / |w (faceAxis f)| ∧
      w (faceOther f j) / |w (faceAxis f)| ≤ 1 := by
    rw [le_div_iff₀ hs, div_le_iff₀ hs]
    have : |w (faceOther f j)| ≤ |w (faceAxis f)| := ha (faceOther f j)
    constructor <;> [linarith [neg_abs_le (w (faceOther f j))];
      linarith [le_abs_self (w (faceOther f j))]]
  refine ⟨f, ![m 1, m 2, m 3, |w (faceAxis f)|, w (faceOther f 0) / |w (faceAxis f)|,
    w (faceOther f 1) / |w (faceAxis f)|], ?_, ?_, ?_⟩
  · have hb := hD.polar_bounds hm hm0
    rw [D.inDomain_polar]
    refine ⟨hb 0, hb 1, hb 2, ⟨hs.le, hw _⟩, hv 0, hv 1⟩
  · funext i
    fin_cases i <;> simp [ChartData.m, hm0]
  · simp only [ChartKind.w, ChartKind.face, ChartKind.s, ChartKind.v]
    simpa using faceW_eq hs hsign

end Nieuwland.HigherDimensions.Charts
