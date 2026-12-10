import HigherDimensions.Modules.Check.Code.Formula
import HigherDimensions.Modules.Charts.Maps
import HigherDimensions.Modules.Pose.Quaternion
import Mathlib.Tactic

/-!
# The generic formulas over `ℝ`

- `IsHom`: a map preserving `+`, `-`, `*`, negation and the constants commutes with every formula
  (`mOf_hom`, `wOf_hom`, `sOf_hom`, `phiNum_hom`, `phiDen_hom`, `lamOf_hom`, `zoneOf_hom`); the
  evaluation of polynomials at a point is one (`Modules/Check/Global.lean`).
- Over `ℝ` the formulas are the charts' maps (`mOf_real`, `wOf_real`, `sOf_real`, `lamOf_real`,
  `zoneOf_real`) and the pose: `phi m w = (phiDen m w)⁻¹ • phiNum m w` (`phi_eq`).
-/

namespace Nieuwland.HigherDimensions.Check

open Charts

noncomputable instance : Consts ℝ where
  int n := n
  dy n e := n * (2 : ℝ) ^ e

@[simp] theorem consts_int_real (n : Int) : (Consts.int n : ℝ) = n := rfl
@[simp] theorem consts_dy_real (n e : Int) : (Consts.dy n e : ℝ) = n * (2 : ℝ) ^ e := rfl

namespace Formula

section Hom

variable {R S : Type} [Add R] [Sub R] [Mul R] [Neg R] [Consts R]
  [Add S] [Sub S] [Mul S] [Neg S] [Consts S]

/-- A map preserving the operations of the formulas. -/
structure IsHom (f : R → S) : Prop where
  add : ∀ a b, f (a + b) = f a + f b
  sub : ∀ a b, f (a - b) = f a - f b
  mul : ∀ a b, f (a * b) = f a * f b
  neg : ∀ a, f (-a) = -f a
  int : ∀ n, f (Consts.int n) = Consts.int n
  dy : ∀ n e, f (Consts.dy n e) = Consts.dy n e

variable {f : R → S} (hf : IsHom f)
include hf

theorem one_hom : f one = one := hf.int 1

theorem qmul_hom (a b : Fin 4 → R) (i : Fin 4) : f (qmul a b i) = qmul (f ∘ a) (f ∘ b) i := by
  fin_cases i <;> simp [qmul, hf.add, hf.sub, hf.mul]

theorem phiNum_hom (m : Fin 4 → R) (w : Fin 3 → R) (i j : Fin 4) :
    f (phiNum m w i j) = phiNum (f ∘ m) (f ∘ w) i j := by
  have hL : ∀ l, f (phiLeft m w l) = phiLeft (f ∘ m) (f ∘ w) l := by
    intro l
    simp only [phiLeft, hf.neg]
    rw [qmul_hom hf]
    congr 2
    funext k
    fin_cases k <;> simp [onePlus, one_hom hf]
  have hR : ∀ l, f (phiRight m w l) = phiRight (f ∘ m) (f ∘ w) l := by
    intro l
    simp only [phiRight]
    rw [qmul_hom hf]
    congr 1
    funext k
    fin_cases k <;> simp [oneMinus, one_hom hf, hf.neg]
  simp only [phiNum, phiNumOf]
  rw [qmul_hom hf]
  congr 1
  · funext k
    fin_cases j <;> fin_cases k <;> simp [mulConjBasis, hL, hf.neg]
  · funext k
    simp [hR]

theorem phiDen_hom (m : Fin 4 → R) (w : Fin 3 → R) :
    f (phiDen m w) = phiDen (f ∘ m) (f ∘ w) := by
  simp [phiDen, hf.add, hf.mul, one_hom hf]

theorem spotSubs_hom (dir : Fin 8) (sigma : Nat) (z : Fin 6 → R) (i : Fin 6) :
    f (spotSubs dir sigma z i) = spotSubs dir sigma (f ∘ z) i := by
  unfold spotSubs
  split_ifs <;> simp [hf.add, hf.mul, hf.int, hf.dy]

theorem cornerSign_hom (c : Fin 4) (j : Fin 2) : f (cornerSign (R := R) c j) = cornerSign c j := by
  unfold cornerSign
  split_ifs <;> simp [hf.int, one_hom hf]

theorem cuspSubs_hom (dir c : Fin 4) (z : Fin 6 → R) (i : Fin 6) :
    f (cuspSubs dir c z i) = cuspSubs dir c (f ∘ z) i := by
  have hoff : ∀ j, f (if j = cuspDirs dir then z j else z (cuspDirs dir) * z j) =
      if j = cuspDirs dir then (f ∘ z) j else (f ∘ z) (cuspDirs dir) * (f ∘ z) j := by
    intro j
    split_ifs <;> simp [hf.mul]
  fin_cases i <;> simp [cuspSubs, hf.mul, hf.sub, cornerSign_hom hf, one_hom hf, hoff]

theorem sOf_hom (k : ChartKind) (z : Fin 6 → R) : f (sOf k z) = sOf k (f ∘ z) := by
  rcases k with _ | ⟨_, _, p⟩ | ⟨_, _, _, p⟩
  · rfl
  · cases p <;> simp [sOf, hf.mul]
  · cases p <;> simp [sOf, hf.mul, spotSubs_hom hf, cuspSubs_hom hf]

theorem vOf_hom (k : ChartKind) (z : Fin 6 → R) (j : Fin 2) :
    f (vOf k z j) = vOf k (f ∘ z) j := by
  rcases k with _ | ⟨_, _, p⟩ | ⟨_, _, _, p⟩
  · rfl
  · rfl
  · cases p <;> simp [vOf, spotSubs_hom hf, cuspSubs_hom hf]

theorem wOf_hom (k : ChartKind) (z : Fin 6 → R) (i : Fin 3) :
    f (wOf k z i) = wOf k (f ∘ z) i := by
  simp only [wOf, hf.mul, sOf_hom hf, faceDir]
  split_ifs <;> simp [hf.int, vOf_hom hf]

theorem edgeM_hom (D : ChartData) (e : Fin 6) (x ρ φ : R) (i : Fin 4) :
    f (edgeM D e x ρ φ i) = edgeM D e (f x) (f ρ) (f φ) i := by
  simp [edgeM, rayV, hf.add, hf.sub, hf.mul, hf.int, one_hom hf]

theorem rayM_hom (D : ChartData) (r : Fin 4) (e : Fin 6) (ρ φ₁ φ₂ : R) (i : Fin 4) :
    f (rayM D r e ρ φ₁ φ₂ i) = rayM D r e (f ρ) (f φ₁) (f φ₂) i := by
  simp [rayM, rayV, hf.add, hf.sub, hf.mul, hf.int, one_hom hf]

theorem mOf_hom (D : ChartData) (k : ChartKind) (z : Fin 6 → R) (i : Fin 4) :
    f (mOf D k z i) = mOf D k (f ∘ z) i := by
  rcases k with _ | ⟨_, _, p⟩ | ⟨_, _, _, p⟩
  · fin_cases i <;> simp [mOf, one_hom hf]
  · cases p <;> simp [mOf, edgeM_hom hf, hf.mul]
  · cases p <;> simp [mOf, rayM_hom hf, hf.mul, spotSubs_hom hf, cuspSubs_hom hf]

theorem lamOf_hom (D : ChartData) (m : Fin 4 → R) (k : Fin 4) :
    f (lamOf D m k) = lamOf D (f ∘ m) k := by
  simp [lamOf, hf.add, hf.mul, hf.int]

theorem zoneOf_hom (D : ChartData) (zone : Zone) (k : ChartKind) (z : Fin 6 → R) :
    (zoneOf D zone k z).map f = zoneOf D zone k (f ∘ z) := by
  have hl : ∀ j, f (lamOf D (mOf D k z) j) = lamOf D (mOf D k (f ∘ z)) j := by
    intro j
    rw [lamOf_hom hf]
    congr 1
    funext i
    exact mOf_hom hf D k z i
  cases zone with
  | edge e => simp [zoneOf, hf.add, hf.sub, hf.mul, hf.dy, hl, sOf_hom hf, one_hom hf]
  | ray r => simp [zoneOf, hf.add, hf.sub, hf.mul, hf.dy, hl, sOf_hom hf, one_hom hf]
  | spot sigma =>
    rcases k with _ | ⟨_, _, p⟩ | ⟨_, _, _, p⟩ <;> try cases p
    all_goals simp [zoneOf, hf.sub, hf.neg, hf.mul, hf.dy]
  | corner => simp [zoneOf, hf.sub, hf.dy, one_hom hf]
  | cusp c => simp [zoneOf, hf.sub, hf.add, hf.neg, hf.mul, hf.dy, cornerSign_hom hf]

end Hom

/-! ## Over `ℝ` -/

@[simp] theorem one_real : (one : ℝ) = 1 := by simp [one]

theorem spotSubs_real (dir : Fin 8) (sigma : Nat) (z : Fin 6 → ℝ) :
    spotSubs dir sigma z = Charts.spotSubs dir sigma z := by
  funext i
  simp only [spotSubs, Charts.spotSubs]
  split_ifs <;> simp <;> ring

theorem cornerSign_real (c : Fin 4) (j : Fin 2) :
    cornerSign (R := ℝ) c j = Charts.cornerSign c j := by
  simp only [cornerSign, Charts.cornerSign]
  split_ifs <;> simp

theorem cuspSubs_real (dir c : Fin 4) (z : Fin 6 → ℝ) :
    cuspSubs dir c z = Charts.cuspSubs dir c z := by
  funext i
  fin_cases i <;> simp [cuspSubs, Charts.cuspSubs, cornerSign_real]

theorem sOf_real (k : ChartKind) (z : Fin 6 → ℝ) : sOf k z = k.s z := by
  rcases k with _ | ⟨_, _, p⟩ | ⟨_, _, _, p⟩
  · rfl
  · cases p <;> rfl
  · cases p <;> simp [sOf, ChartKind.s, spotSubs_real, cuspSubs_real]

theorem vOf_real (k : ChartKind) (z : Fin 6 → ℝ) (j : Fin 2) : vOf k z j = k.v z j := by
  rcases k with _ | ⟨_, _, p⟩ | ⟨_, _, _, p⟩
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · cases p <;> fin_cases j <;> simp [vOf, ChartKind.v, spotSubs_real, cuspSubs_real]

theorem wOf_real (k : ChartKind) (z : Fin 6 → ℝ) : wOf k z = k.w z := by
  funext i
  simp only [wOf, ChartKind.w, faceW, Charts.faceDir, faceDir, sOf_real, vOf_real, Pi.smul_apply,
    smul_eq_mul]
  split_ifs <;> simp

theorem mOf_real (D : ChartData) (k : ChartKind) (z : Fin 6 → ℝ) : mOf D k z = D.m k z := by
  funext i
  rcases k with _ | ⟨_, _, p⟩ | ⟨_, _, _, p⟩
  · fin_cases i <;> simp [mOf, ChartData.m]
  · cases p <;> simp [mOf, ChartData.m, edgeM, ChartData.edgeM, rayV, ChartData.rayVec]
  · cases p <;>
      simp [mOf, ChartData.m, rayM, ChartData.rayM, rayV, ChartData.rayVec, spotSubs_real,
        cuspSubs_real]

theorem lamOf_real (D : ChartData) (m : Fin 4 → ℝ) (k : Fin 4) : lamOf D m k = D.lam m k := by
  simp [lamOf, ChartData.lam, Fin.sum_univ_four]

set_option linter.flexible false in
theorem zoneOf_real (D : ChartData) (zone : Zone) (k : ChartKind) (z : Fin 6 → ℝ) :
    zoneOf D zone k z = (D.zonePolys zone k).map fun p => p z := by
  have hl : ∀ j, lamOf D (mOf D k z) j = D.lam (D.m k z) j := by
    intro j; rw [lamOf_real, mOf_real]
  cases zone <;> (try rcases k with _ | ⟨_, _, p⟩ | ⟨_, _, _, p⟩) <;> (try cases p) <;>
    simp [zoneOf, ChartData.zonePolys, hl, sOf_real, cornerSign_real, Fin.sum_univ_four] <;>
    (try ring_nf) <;> (try simp)

/-- **The pose from the formulas**: `phi m w = D⁻¹ • N` with `N = phiNum m w` and
`D = phiDen m w`. -/
theorem phi_eq (m : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    Pose.phi m w = (phiDen m w)⁻¹ • Matrix.of (phiNum m w) := by
  have hden : Quaternion.normSq (Pose.toQuat m) * (1 + Quaternion.normSq (Pose.pureQuat w)) =
      phiDen m w := by
    simp [Quaternion.normSq_def', Pose.toQuat, Pose.pureQuat, phiDen]; ring
  ext i j
  simp only [Pose.phi, Pose.phiMap, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    hden]
  congr 1
  fin_cases i <;> fin_cases j <;>
    simp [Pose.ofQuat, Pose.toQuat, Pose.pureQuat, phiNum, phiNumOf, phiLeft, phiRight,
      mulConjBasis, qmul, onePlus, oneMinus] <;> ring

theorem phiDen_pos {m : Fin 4 → ℝ} (hm : m ≠ 0) (w : Fin 3 → ℝ) : 0 < phiDen m w := by
  have h1 : 0 < m 0 * m 0 + m 1 * m 1 + m 2 * m 2 + m 3 * m 3 := by
    by_contra h
    apply hm
    funext i
    have := mul_self_nonneg (m 0); have := mul_self_nonneg (m 1)
    have := mul_self_nonneg (m 2); have := mul_self_nonneg (m 3)
    fin_cases i <;> simp <;> nlinarith
  have h2 : 0 < (1 : ℝ) + (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) := by
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]
  simp only [phiDen, one_real]
  exact mul_pos h1 h2

/-- `zoneOf` is `zoneOfL` at the chart's chamber weights. -/
theorem zoneOf_eq_zoneOfL {R : Type} [Mul R] [Add R] [Sub R] [Neg R] [Consts R]
    (D : ChartData) (zone : Zone) (k : ChartKind) (z : Fin 6 → R) :
    zoneOf D zone k z = zoneOfL D (lamOf D (mOf D k z)) zone k z := by
  cases zone <;> rfl

end Formula

end Nieuwland.HigherDimensions.Check
