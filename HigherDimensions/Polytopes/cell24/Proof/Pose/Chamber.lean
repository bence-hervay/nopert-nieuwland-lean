import HigherDimensions.Polytopes.cell24.Proof.Basic

/-!
# The chamber of the symmetry group

The closed chamber of `W` is the cone over its four rays `n = (1, 0, 0, 0)`, `p = (1, 1, 0, 0)`,
`e = (2, 1, 1, 0)` and `t = (3, 1, 1, 1)`. A point `m` is `Σₖ lam m k • rayₖ`, so the chamber is
`lam m ≥ 0` (`lam_of_m`, `CHAMBER_INEQ` in `code/nopert4/src/chart.rs`). Its walls are the mirrors
of the four simple reflections `m₁ ↔ m₂`, `m₂ ↔ m₃`, `m₃ ↦ -m₃` and the reflection in
`(1, -1, -1, -1)^⊥`.
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

/-- The weights of `m` on the chamber's rays `n, p, e, t`: `m = Σₖ lam m k • rayₖ`. -/
def lam (m : V4) : Fin 4 → ℝ :=
  ![m 0 - m 1 - m 2 - m 3, m 1 - m 2, m 2 - m 3, m 3]

/-- The closed **chamber**: the cone over `n = (1, 0, 0, 0)`, `p = (1, 1, 0, 0)`, `e = (2, 1, 1, 0)`
and `t = (3, 1, 1, 1)`. For `m = (1, a, b, c)` it is `a + b + c ≤ 1`, `a ≥ b ≥ c ≥ 0`. -/
def chamber : Set V4 :=
  {m | ∀ k, 0 ≤ lam m k}

/-- Example: `m = (1, 1/2, 1/4, 0) = (n + p + e) / 4` has weights `(1/4, 1/4, 1/4, 0)` on the rays,
so it is in the chamber. -/
example : lam ![1, 1/2, 1/4, 0] = ![1/4, 1/4, 1/4, 0] := by
  ext k
  fin_cases k <;> norm_num [lam]

example : ![1, 1/2, 1/4, 0] ∈ chamber := fun k => by
  fin_cases k <;> norm_num [lam]

/-- Example: the vertex `e₀ + e₃` is not in the chamber (its weight on `e` is `m₂ - m₃ = -1`). -/
example : ![1, 0, 0, 1] ∉ chamber := fun h => by
  have := h 2
  norm_num [lam] at this

end Nieuwland.HigherDimensions.cell24.Proof
