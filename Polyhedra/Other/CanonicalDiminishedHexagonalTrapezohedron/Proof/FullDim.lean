import Polyhedra.Other.CanonicalDiminishedHexagonalTrapezohedron.Definition
import Modules.Check.Leaf.FullDim
import Modules.Check.Number.Theta

set_option linter.style.longLine false

/-!
# The fixture `other/canonical-diminished-hexagonal-trapezohedron` is full-dimensional

The points of `Other.CanonicalDiminishedHexagonalTrapezohedron.polyhedron` times `22400` as exact values in
`ZTheta root`, exported by `code/lean-export dim`: three of their differences are linearly
independent (`spanOk`, checked by the kernel), so their polyhedron is full-dimensional
(`Polyhedron.fullDim_of_spanOk`), and scaled back (`eq_smul`, `Polyhedron.FullDim.smul`), so is
`Other.CanonicalDiminishedHexagonalTrapezohedron.polyhedron`.
-/

namespace Nieuwland.Polyhedra.OtherCanonicalDiminishedHexagonalTrapezohedronDim

open Check

@[inherit_doc] local notation "θ" => Nieuwland.Other.CanonicalDiminishedHexagonalTrapezohedron.theta

/-- The root `θ`, with `α = 1 θ` a root of a monic integer polynomial, enclosed in
`[Xl/D, Xh/D]`. -/
def root : Root :=
  ⟨[400, 0, -1728, 0, 536, 0, -48, 0, 1], 57/10, 59/10,
    1, [400, 0, -1728, 0, 536, 0, -48, 0, 1],
    64, 369, 372, 378, 6,
    13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096,
    77658233778151666373449692662114170523689927148110502660179261697956330311616890921131030196098227418757460880607349887484173424643855154541620633168295709,
    77658233778151666373449692662114170523689927148110502660179261697956330311616890921131030196098227418757460880607349887484173424643855154541620633168295710,
    by decide +kernel⟩

theorem root_α : root.α = (1 : ℕ) * θ := rfl

theorem root_n : root.n = 8 := rfl

/-- The points of `Other.CanonicalDiminishedHexagonalTrapezohedron.polyhedron` times `22400`. -/
def points : List (V3 (ZTheta root)) := [
    ⟨⟨[0]⟩, ⟨[0]⟩, ⟨[0, -131320, 0, 52780, 0, -4970, 0, 105]⟩⟩,
    ⟨⟨[0, -75040, 0, 17808, 0, -1400, 0, 28]⟩, ⟨[0]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩,
    ⟨⟨[0, -37520, 0, 8904, 0, -700, 0, 14]⟩, ⟨[-39200, 0, 35392, 0, -4760, 0, 112]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩,
    ⟨⟨[0, 37520, 0, -8904, 0, 700, 0, -14]⟩, ⟨[-39200, 0, 35392, 0, -4760, 0, 112]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩,
    ⟨⟨[0, 75040, 0, -17808, 0, 1400, 0, -28]⟩, ⟨[0]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩,
    ⟨⟨[0, 37520, 0, -8904, 0, 700, 0, -14]⟩, ⟨[39200, 0, -35392, 0, 4760, 0, -112]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩,
    ⟨⟨[0, -37520, 0, 8904, 0, -700, 0, 14]⟩, ⟨[39200, 0, -35392, 0, 4760, 0, -112]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩,
    ⟨⟨[0, -44160, 0, 11120, 0, -960, 0, 20]⟩, ⟨[-15600, 0, 15000, 0, -2100, 0, 50]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩,
    ⟨⟨[0]⟩, ⟨[-31200, 0, 30000, 0, -4200, 0, 100]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩,
    ⟨⟨[0, 44160, 0, -11120, 0, 960, 0, -20]⟩, ⟨[-15600, 0, 15000, 0, -2100, 0, 50]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩,
    ⟨⟨[0, 44160, 0, -11120, 0, 960, 0, -20]⟩, ⟨[15600, 0, -15000, 0, 2100, 0, -50]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩,
    ⟨⟨[0]⟩, ⟨[31200, 0, -30000, 0, 4200, 0, -100]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩,
    ⟨⟨[0, -44160, 0, 11120, 0, -960, 0, 20]⟩, ⟨[15600, 0, -15000, 0, 2100, 0, -50]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩]

theorem span_ok : spanOk points 0 1 2 3 = true := by
  decide +kernel

/-! The points, scaled back, are the fixture's. -/

theorem pt0 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0]⟩, ⟨[0]⟩, ⟨[0, -131320, 0, 52780, 0, -4970, 0,
    105]⟩⟩ : V3 (ZTheta root)) = ![polyEval [0] θ, polyEval [0] θ, polyEval [0, -469/80, 0, 377/160,
    0, -71/320, 0, 3/640] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt1 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, -75040, 0, 17808, 0, -1400, 0, 28]⟩, ⟨[0]⟩,
    ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩ : V3 (ZTheta root)) = ![polyEval [0, -67/20, 0,
    159/200, 0, -1/16, 0, 1/800] θ, polyEval [0] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0,
    -9/3200] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt2 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, -37520, 0, 8904, 0, -700, 0, 14]⟩, ⟨[-39200, 0,
    35392, 0, -4760, 0, 112]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0, -67/40, 0, 159/400, 0, -1/32, 0, 1/1600] θ, polyEval [-7/4, 0, 79/50, 0, -17/80,
    0, 1/200] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt3 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, 37520, 0, -8904, 0, 700, 0, -14]⟩, ⟨[-39200, 0,
    35392, 0, -4760, 0, 112]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0, 67/40, 0, -159/400, 0, 1/32, 0, -1/1600] θ, polyEval [-7/4, 0, 79/50, 0, -17/80,
    0, 1/200] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt4 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, 75040, 0, -17808, 0, 1400, 0, -28]⟩, ⟨[0]⟩,
    ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩ : V3 (ZTheta root)) = ![polyEval [0, 67/20, 0,
    -159/200, 0, 1/16, 0, -1/800] θ, polyEval [0] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0,
    -9/3200] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt5 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, 37520, 0, -8904, 0, 700, 0, -14]⟩, ⟨[39200, 0,
    -35392, 0, 4760, 0, -112]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0, 67/40, 0, -159/400, 0, 1/32, 0, -1/1600] θ, polyEval [7/4, 0, -79/50, 0, 17/80,
    0, -1/200] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt6 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, -37520, 0, 8904, 0, -700, 0, 14]⟩, ⟨[39200, 0,
    -35392, 0, 4760, 0, -112]⟩, ⟨[0, 61320, 0, -27188, 0, 2870, 0, -63]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0, -67/40, 0, 159/400, 0, -1/32, 0, 1/1600] θ, polyEval [7/4, 0, -79/50, 0, 17/80,
    0, -1/200] θ, polyEval [0, 219/80, 0, -971/800, 0, 41/320, 0, -9/3200] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt7 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, -44160, 0, 11120, 0, -960, 0, 20]⟩, ⟨[-15600,
    0, 15000, 0, -2100, 0, 50]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0, -69/35, 0, 139/280, 0, -3/70, 0, 1/1120] θ, polyEval [-39/56, 0, 75/112, 0,
    -3/32, 0, 1/448] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt8 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0]⟩, ⟨[-31200, 0, 30000, 0, -4200, 0, 100]⟩, ⟨[0,
    18760, 0, -7540, 0, 710, 0, -15]⟩⟩ : V3 (ZTheta root)) = ![polyEval [0] θ, polyEval [-39/28, 0,
    75/56, 0, -3/16, 0, 1/224] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt9 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, 44160, 0, -11120, 0, 960, 0, -20]⟩, ⟨[-15600,
    0, 15000, 0, -2100, 0, 50]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0, 69/35, 0, -139/280, 0, 3/70, 0, -1/1120] θ, polyEval [-39/56, 0, 75/112, 0,
    -3/32, 0, 1/448] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt10 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, 44160, 0, -11120, 0, 960, 0, -20]⟩, ⟨[15600,
    0, -15000, 0, 2100, 0, -50]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0, 69/35, 0, -139/280, 0, 3/70, 0, -1/1120] θ, polyEval [39/56, 0, -75/112, 0, 3/32,
    0, -1/448] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt11 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0]⟩, ⟨[31200, 0, -30000, 0, 4200, 0, -100]⟩, ⟨[0,
    18760, 0, -7540, 0, 710, 0, -15]⟩⟩ : V3 (ZTheta root)) = ![polyEval [0] θ, polyEval [39/28, 0,
    -75/56, 0, 3/16, 0, -1/224] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ] :=
    by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem pt12 : (1 / 22400 : ℝ) • Exact.reV (⟨⟨[0, -44160, 0, 11120, 0, -960, 0, 20]⟩, ⟨[15600,
    0, -15000, 0, 2100, 0, -50]⟩, ⟨[0, 18760, 0, -7540, 0, 710, 0, -15]⟩⟩ : V3 (ZTheta root)) =
    ![polyEval [0, -69/35, 0, 139/280, 0, -3/70, 0, 1/1120] θ, polyEval [39/56, 0, -75/112, 0, 3/32,
    0, -1/448] θ, polyEval [0, 67/80, 0, -377/1120, 0, 71/2240, 0, -3/4480] θ] := by
  refine Exact.smul_reV_eq ?_ ?_ ?_ <;>
    exact ZTheta.smul_re_eq (S := 22400) (by norm_num) (by decide +kernel)

theorem eq_smul : Other.CanonicalDiminishedHexagonalTrapezohedron.polyhedron = (Polyhedron.ofPoints points).smul (1 / 22400) := by
  refine Polyhedron.eq_smul_ofPoints rfl ?_
  simp only [points, List.map_cons, List.map_nil, pt0, pt1, pt2, pt3, pt4, pt5, pt6, pt7, pt8,
    pt9, pt10, pt11, pt12]

end Nieuwland.Polyhedra.OtherCanonicalDiminishedHexagonalTrapezohedronDim

namespace Nieuwland.Polyhedra

/-- **The fixture `other/canonical-diminished-hexagonal-trapezohedron` is full-dimensional.** -/
theorem otherCanonicalDiminishedHexagonalTrapezohedron_fullDim : Other.CanonicalDiminishedHexagonalTrapezohedron.polyhedron.FullDim := by
  rw [OtherCanonicalDiminishedHexagonalTrapezohedronDim.eq_smul]
  exact (Check.Polyhedron.fullDim_of_spanOk OtherCanonicalDiminishedHexagonalTrapezohedronDim.span_ok).smul (by norm_num)

end Nieuwland.Polyhedra
