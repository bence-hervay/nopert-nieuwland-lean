import HigherDimensions.Modules.Charts.Code.Kinds

/-!
# The 24-cell's charts: its data (core only)

The chamber of `W(F₄)` is the cone over the rays `n = (1, 0, 0, 0)`, `p = (1, 1, 0, 0)`,
`e = (2, 1, 1, 0)` and `t = (3, 1, 1, 1)` (`RAYS_H` in `code/nopert4/src/chart.rs`); the weights of
`m` on them are `(m₀ - m₁ - m₂ - m₃, m₁ - m₂, m₂ - m₃, m₃)` (`lam_of_m`). For `m = (1, a, b, c)` the
chamber is `a + b + c ≤ 1`, `a ≥ b ≥ c ≥ 0`, inside the polar chart's `a ∈ [0, 1]`,
`b, c ∈ [0, 1/2]`.

The degenerate places (notes/cell24/solver-plan.md section 4b): the spots `Γ_n` (ray n, edge np,
`σ₀ = 1`) and `Γ_p` (ray p, edge np, `σ₀ = 1/2`) on cube faces 0 and 1 (`SPOTS`), and the cusps at
ray e, edge pe, axis `±(1, -1, -1)` and ray t, edge nt, axis `±(1, 1, 1)` (`CUSPS`).

With these, `chartData.atlasRoot` is the solver's root list (runs/cell24/patch/atlas-new.jsonl,
463,040 lines, compared in full).
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Nieuwland.HigherDimensions.Charts

/-- The 24-cell's chart data. -/
def chartData : ChartData where
  rays
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
    | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 0
    | 3, 0 => 3 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 1
  weights
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => -1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => -1
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1
  polarRange
    | 0 => 8 | 1 => 4 | 2 => 4
  spots := [⟨0, 0, 4, [0, 1]⟩, ⟨1, 0, 2, [0, 1]⟩]
  cusps := [⟨2, 3, fun | 0 => 1 | 1 => -1 | 2 => -1⟩, ⟨3, 2, fun _ => 1⟩]

/-- The atlas has 463,040 root boxes: 2,080 polar ones per face and 1,024 for each of 440 zoom
charts. -/
theorem chartData_atlasSize : chartData.atlasSize = 463040 := by decide +kernel

end Nieuwland.HigherDimensions.cell24.Proof
