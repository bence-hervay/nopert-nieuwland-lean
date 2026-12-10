import HigherDimensions.Modules.Check.Formula
import HigherDimensions.Modules.Check.Cells

/-!
# The global maps evaluate to the chart's maps

The evaluation of polynomials at a point is a homomorphism of the formulas (`isHom_eval`), so the
exact global maps of a chart kind evaluate to its real maps (`globalMaps_n`, `globalMaps_d`,
`eval_lamOf`, `eval_zoneOf`). A chart point `z : Fin 6 → ℝ` is the point `ext z` of `ℕ → ℝ`
(zero beyond the six variables); the root's cell contains `ext z` for `z` in the box
(`mem_ofBox`).
-/

namespace Nieuwland.HigherDimensions.Check

open Arith Charts

/-- **Evaluation is a homomorphism** of the formulas. -/
theorem isHom_eval (x : ℕ → ℝ) : Formula.IsHom (fun p : Poly => p.eval x) where
  add a b := Poly.eval_add' a b x
  sub a b := Poly.eval_sub' a b x
  mul a b := Poly.eval_mul' a b x
  neg a := Poly.eval_neg' a x
  int n := by simp [Consts.int, Dy.val]
  dy n e := by simp [Consts.dy, Dy.val]

theorem memo_eq {n : ℕ} (f : Fin n → Poly) : memo f = f := by
  funext i
  simp [memo, Array.getD_eq_getD_getElem?, i.2]

theorem eval_comp_zVars (x : ℕ → ℝ) :
    (fun p : Poly => p.eval x) ∘ zVars = fun i : Fin 6 => x i := by
  funext i
  simp [zVars]

/-- A chart point as a point of `ℕ → ℝ`. -/
noncomputable def ext (z : Fin 6 → ℝ) : ℕ → ℝ := fun i => if h : i < 6 then z ⟨i, h⟩ else 0

@[simp] theorem ext_fin (z : Fin 6 → ℝ) : (fun i : Fin 6 => ext z i) = z := by
  funext i
  simp [ext, i.2]

theorem ext_ge (z : Fin 6 → ℝ) {i : ℕ} (hi : 6 ≤ i) : ext z i = 0 := by
  simp [ext, not_lt.mpr hi]

variable (D : ChartData) (T : NormalTables) (k : ChartKind)

theorem eval_mOf (x : ℕ → ℝ) (a : Fin 4) :
    (Formula.mOf D k zVars a).eval x = D.m k (fun i : Fin 6 => x i) a := by
  rw [Formula.mOf_hom (isHom_eval x) D k zVars a, eval_comp_zVars, Formula.mOf_real]

theorem eval_wOf (x : ℕ → ℝ) (a : Fin 3) :
    (Formula.wOf k zVars a).eval x = k.w (fun i : Fin 6 => x i) a := by
  rw [Formula.wOf_hom (isHom_eval x) k zVars a, eval_comp_zVars, Formula.wOf_real]

theorem comp_mOf (x : ℕ → ℝ) :
    (fun p : Poly => p.eval x) ∘ Formula.mOf D k zVars = D.m k (fun i : Fin 6 => x i) :=
  funext fun a => eval_mOf D k x a

theorem comp_wOf (x : ℕ → ℝ) :
    (fun p : Poly => p.eval x) ∘ Formula.wOf k zVars = k.w (fun i : Fin 6 => x i) :=
  funext fun a => eval_wOf k x a

/-- **The pose's numerator**: entry `4 i + j` of the global maps. -/
theorem globalMaps_n (x : ℕ → ℝ) (i j : Fin 4) :
    ((globalMaps D T k).n.getD (4 * i + j) 0).eval x =
      Formula.phiNum (D.m k (fun a : Fin 6 => x a)) (k.w (fun a : Fin 6 => x a)) i j := by
  have hlt : 4 * (i : ℕ) + j < 16 := by omega
  have hi : (4 * (i : ℕ) + j) / 4 = i := by omega
  have hj : (4 * (i : ℕ) + j) % 4 = j := by omega
  simp only [globalMaps, memo_eq, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt,
    dite_true, Option.getD_some]
  have e : (⟨(4 * (i : ℕ) + j) / 4, by omega⟩ : Fin 4) = i := Fin.ext hi
  have e' : (⟨(4 * (i : ℕ) + j) % 4, by omega⟩ : Fin 4) = j := Fin.ext hj
  rw [e, e']
  have := Formula.phiNum_hom (isHom_eval x) (Formula.mOf D k zVars) (Formula.wOf k zVars) i j
  simp only [Formula.phiNum] at this ⊢
  rw [this, comp_mOf, comp_wOf]

/-- **The pose's denominator.** -/
theorem globalMaps_d (x : ℕ → ℝ) :
    (globalMaps D T k).d.eval x =
      Formula.phiDen (D.m k (fun a : Fin 6 => x a)) (k.w (fun a : Fin 6 => x a)) := by
  simp only [globalMaps, memo_eq]
  rw [Formula.phiDen_hom (isHom_eval x), comp_mOf, comp_wOf]

/-- The chamber weights. -/
theorem eval_lamOf (x : ℕ → ℝ) (j : Fin 4) :
    (Formula.lamOf D (memo (Formula.mOf D k zVars)) j).eval x =
      D.lam (D.m k (fun a : Fin 6 => x a)) j := by
  rw [memo_eq, Formula.lamOf_hom (isHom_eval x), comp_mOf, Formula.lamOf_real]

/-- A zone's conditions. -/
theorem eval_zoneOf (x : ℕ → ℝ) (zone : Zone) :
    (Formula.zoneOf D zone k zVars).map (fun p : Poly => p.eval x) =
      (D.zonePolys zone k).map fun p => p (fun a : Fin 6 => x a) := by
  rw [Formula.zoneOf_hom (isHom_eval x), eval_comp_zVars, Formula.zoneOf_real]

/-- The chart kind's chamber weights as polynomials. -/
theorem lamPolys_getD (j : Fin 4) :
    (lamPolys D k).getD j 0 = Formula.lamOf D (memo (Formula.mOf D k zVars)) j := by
  change (Array.ofFn (n := 4) fun j =>
    Formula.lamOf D (memo (Formula.mOf D k zVars)) j).getD j 0 = _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos j.2, Option.getD_some]

/-- A zone's conditions from the chart kind's chamber weights. -/
theorem zoneOfL_lamPolys (zone : Zone) :
    Formula.zoneOfL D (fun j => (lamPolys D k).getD j 0) zone k zVars =
      Formula.zoneOf D zone k zVars := by
  rw [Formula.zoneOf_eq_zoneOfL]
  refine congrArg (fun l => Formula.zoneOfL D l zone k zVars) (funext fun j => ?_)
  rw [lamPolys_getD, memo_eq]

/-- The root's cell contains the chart points of the box. -/
theorem mem_ofBox {b : Box} {z : Fin 6 → ℝ} (hz : b.Mem z) : (Cell.ofBox b).Mem (ext z) := by
  intro i hi
  have h := hz ⟨i, hi⟩
  simp only [Cell.ofBox, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, dite_true,
    Option.getD_some, Dy.val_ofDyadic, ext]
  exact h

end Nieuwland.HigherDimensions.Check
