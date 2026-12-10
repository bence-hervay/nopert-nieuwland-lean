import HigherDimensions.Polytopes.cell24.Code.Certificate
import HigherDimensions.Polytopes.cell24.Proof.Geometry.VertexTable
import HigherDimensions.Modules.Check.Root

/-!
# The 24-cell's certificate step is sound

`Code.step j` reads root `j`'s record, compares its chart kind and box with the atlas's root `j`
and checks its tree with `Check.checkRoot` (`Code/Certificate.lean`). Where it accepts, the root is
checked: `RootOK polytope chartData j`, every point of its box has the leaf claim
(`Check.checkRootK_sound`, the cached kind data being the kind's, given that the body tables
list the 24-cell's vertices and that every vertex of `Q` lies in the polar). The certificate's
chunk theorems (`checkChunk … Code.step lo hi data = true`) then give
`∀ j, lo ≤ j → j < hi → RootOK polytope chartData j` (`Certificate.checkChunk_sound`).
-/

namespace Nieuwland.HigherDimensions.cell24.Proof

open Charts

/-- Every vertex of the body tables' `Q` satisfies every facet inequality of the polar. -/
theorem qInPolar_bodyTables : Code.bodyTables.qInPolar = true := by decide +kernel

/-- **The 24-cell's step is sound**: a root whose record `Code.step` accepts is checked. -/
theorem step_sound :
    Certificate.StepSound (fun j => RootOK polytope chartData j) Code.step :=
  Certificate.recordStep_sound (Q := fun k b => ∀ z, b.Mem z → LeafClaim polytope chartData k z)
    fun k _ _ h => Check.checkRootK_sound chartData Code.normalTables bodyTables_listsVertices
      qInPolar_bodyTables (Check.cachedKind_kindCache chartData Code.normalTables _ k) h

end Nieuwland.HigherDimensions.cell24.Proof
