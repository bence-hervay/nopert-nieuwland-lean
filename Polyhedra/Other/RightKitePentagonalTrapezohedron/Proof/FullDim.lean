import Polyhedra.Other.RightKitePentagonalTrapezohedron.Definition
import Modules.Check.Leaf.FullDim
import Modules.Check.Number.Theta

set_option linter.style.longLine false

/-!
# The fixture `other/right-kite-pentagonal-trapezohedron` is full-dimensional

The points of `Other.RightKitePentagonalTrapezohedron.polyhedron` times `10` as exact values in `ZTheta root`,
exported by `code/lean-export dim`: three of their differences are linearly independent (`spanOk`,
checked by the kernel), so their polyhedron is full-dimensional (`Polyhedron.fullDim_of_spanOk`),
and scaled back (`eq_smul`, `Polyhedron.FullDim.smul`), so is
`Other.RightKitePentagonalTrapezohedron.polyhedron`.
-/

namespace Nieuwland.Polyhedra.OtherRightKitePentagonalTrapezohedronDim

open Check

@[inherit_doc] local notation "θ" => Nieuwland.Other.RightKitePentagonalTrapezohedron.theta

/-- The root `θ`, with `α = 1 θ` a root of a monic integer polynomial, enclosed in
`[Xl/D, Xh/D]`. -/
def root : Root :=
  ⟨[-4, 0, -2, 0, 1], 7/4, 15/8,
    1, [-4, 0, -2, 0, 1],
    32, 56, 59, 60, 3,
    13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096,
    24119405438565751094960683197049839356065122121469112224525493859335696073746326546254200317081714237731696054282063556827212928078940739636915740227458294,
    24119405438565751094960683197049839356065122121469112224525493859335696073746326546254200317081714237731696054282063556827212928078940739636915740227458295,
    by decide +kernel⟩

theorem root_α : root.α = (1 : ℕ) * θ := rfl

theorem root_n : root.n = 4 := rfl

/-- The points of `Other.RightKitePentagonalTrapezohedron.polyhedron` times `10`. -/
def points : List (V3 (ZTheta root)) := [
    ⟨⟨[0]⟩, ⟨[10]⟩, ⟨[0, 0, 5]⟩⟩,
    ⟨⟨[0]⟩, ⟨[-10]⟩, ⟨[0, 0, -5]⟩⟩,
    ⟨⟨[0]⟩, ⟨[14, 4, -4, -4]⟩, ⟨[-8, 12, 3, -2]⟩⟩,
    ⟨⟨[0, -10, 0, 5]⟩, ⟨[14, 4, -4, 1]⟩, ⟨[-8, 2, 3, -2]⟩⟩,
    ⟨⟨[0, 10, 0, -5]⟩, ⟨[14, 4, -4, 1]⟩, ⟨[-8, 2, 3, -2]⟩⟩,
    ⟨⟨[0, 10]⟩, ⟨[14, -6, -4, 1]⟩, ⟨[-8, -8, 3, 3]⟩⟩,
    ⟨⟨[0, -10]⟩, ⟨[14, -6, -4, 1]⟩, ⟨[-8, -8, 3, 3]⟩⟩,
    ⟨⟨[0]⟩, ⟨[-14, -4, 4, 4]⟩, ⟨[8, -12, -3, 2]⟩⟩,
    ⟨⟨[0, 10, 0, -5]⟩, ⟨[-14, -4, 4, -1]⟩, ⟨[8, -2, -3, 2]⟩⟩,
    ⟨⟨[0, -10, 0, 5]⟩, ⟨[-14, -4, 4, -1]⟩, ⟨[8, -2, -3, 2]⟩⟩,
    ⟨⟨[0, -10]⟩, ⟨[-14, 6, 4, -1]⟩, ⟨[8, 8, -3, -3]⟩⟩,
    ⟨⟨[0, 10]⟩, ⟨[-14, 6, 4, -1]⟩, ⟨[8, 8, -3, -3]⟩⟩]

theorem span_ok : spanOk points 0 1 2 3 = true := by
  decide +kernel

/-! The points, scaled back, are the fixture's. -/

theorem pt0 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0]⟩, ⟨[10]⟩, ⟨[0, 0, 5]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0] θ, polyEval [1] θ, polyEval [0, 0, 1/2] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt1 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0]⟩, ⟨[-10]⟩, ⟨[0, 0, -5]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0] θ, polyEval [-1] θ, polyEval [0, 0, -1/2] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt2 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0]⟩, ⟨[14, 4, -4, -4]⟩, ⟨[-8, 12, 3, -2]⟩⟩ : V3
    (ZTheta root)) = ![polyEval [0] θ, polyEval [7/5, 2/5, -2/5, -2/5] θ, polyEval [-4/5, 6/5, 3/10,
    -1/5] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt3 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0, -10, 0, 5]⟩, ⟨[14, 4, -4, 1]⟩, ⟨[-8, 2, 3, -2]⟩⟩ :
    V3 (ZTheta root)) = ![polyEval [0, -1, 0, 1/2] θ, polyEval [7/5, 2/5, -2/5, 1/10] θ, polyEval
    [-4/5, 1/5, 3/10, -1/5] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt4 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0, 10, 0, -5]⟩, ⟨[14, 4, -4, 1]⟩, ⟨[-8, 2, 3, -2]⟩⟩ :
    V3 (ZTheta root)) = ![polyEval [0, 1, 0, -1/2] θ, polyEval [7/5, 2/5, -2/5, 1/10] θ, polyEval
    [-4/5, 1/5, 3/10, -1/5] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt5 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0, 10]⟩, ⟨[14, -6, -4, 1]⟩, ⟨[-8, -8, 3, 3]⟩⟩ : V3
    (ZTheta root)) = ![polyEval [0, 1] θ, polyEval [7/5, -3/5, -2/5, 1/10] θ, polyEval [-4/5, -4/5,
    3/10, 3/10] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt6 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0, -10]⟩, ⟨[14, -6, -4, 1]⟩, ⟨[-8, -8, 3, 3]⟩⟩ : V3
    (ZTheta root)) = ![polyEval [0, -1] θ, polyEval [7/5, -3/5, -2/5, 1/10] θ, polyEval [-4/5, -4/5,
    3/10, 3/10] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt7 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0]⟩, ⟨[-14, -4, 4, 4]⟩, ⟨[8, -12, -3, 2]⟩⟩ : V3
    (ZTheta root)) = ![polyEval [0] θ, polyEval [-7/5, -2/5, 2/5, 2/5] θ, polyEval [4/5, -6/5,
    -3/10, 1/5] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt8 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0, 10, 0, -5]⟩, ⟨[-14, -4, 4, -1]⟩, ⟨[8, -2, -3, 2]⟩⟩
    : V3 (ZTheta root)) = ![polyEval [0, 1, 0, -1/2] θ, polyEval [-7/5, -2/5, 2/5, -1/10] θ,
    polyEval [4/5, -1/5, -3/10, 1/5] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt9 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0, -10, 0, 5]⟩, ⟨[-14, -4, 4, -1]⟩, ⟨[8, -2, -3, 2]⟩⟩
    : V3 (ZTheta root)) = ![polyEval [0, -1, 0, 1/2] θ, polyEval [-7/5, -2/5, 2/5, -1/10] θ,
    polyEval [4/5, -1/5, -3/10, 1/5] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt10 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0, -10]⟩, ⟨[-14, 6, 4, -1]⟩, ⟨[8, 8, -3, -3]⟩⟩ : V3
    (ZTheta root)) = ![polyEval [0, -1] θ, polyEval [-7/5, 3/5, 2/5, -1/10] θ, polyEval [4/5, 4/5,
    -3/10, -3/10] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem pt11 : (1 / 10 : ℝ) • Exact.reV (⟨⟨[0, 10]⟩, ⟨[-14, 6, 4, -1]⟩, ⟨[8, 8, -3, -3]⟩⟩ : V3
    (ZTheta root)) = ![polyEval [0, 1] θ, polyEval [-7/5, 3/5, 2/5, -1/10] θ, polyEval [4/5, 4/5,
    -3/10, -3/10] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 10) (by norm_num) (by decide +kernel)

theorem eq_smul : Other.RightKitePentagonalTrapezohedron.polyhedron = (Polyhedron.ofPoints points).smul (1 / 10) := by
  refine Polyhedron.eq_smul_ofPoints rfl ?_
  simp only [points, List.map_cons, List.map_nil, pt0, pt1, pt2, pt3, pt4, pt5, pt6, pt7, pt8,
    pt9, pt10, pt11]

end Nieuwland.Polyhedra.OtherRightKitePentagonalTrapezohedronDim

namespace Nieuwland.Polyhedra

/-- **The fixture `other/right-kite-pentagonal-trapezohedron` is full-dimensional.** -/
theorem otherRightKitePentagonalTrapezohedron_fullDim : Other.RightKitePentagonalTrapezohedron.polyhedron.FullDim := by
  rw [OtherRightKitePentagonalTrapezohedronDim.eq_smul]
  exact (Check.Polyhedron.fullDim_of_spanOk OtherRightKitePentagonalTrapezohedronDim.span_ok).smul (by norm_num)

end Nieuwland.Polyhedra
