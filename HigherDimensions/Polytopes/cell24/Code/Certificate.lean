import HigherDimensions.Modules.Certificate.Code.Format
import HigherDimensions.Modules.Check.Code.Leaf
import HigherDimensions.Polytopes.cell24.Code.Charts
import HigherDimensions.Polytopes.cell24.Code.Tables

/-!
# The 24-cell's certificate step (core only)

The certificate of the 24-cell is a list of records, one per root of the atlas `chartData`, in the
order of the atlas (`Modules/Certificate/Code/Format.lean`, format `CRT1`). `step j` reads root
`j`'s record, compares its chart kind and box with `chartData.atlasRoot j`, and checks its tree
with `Check.checkRoot` on the 24-cell's tables (in the form `checkRootK`, the chart kind's global
data computed once per process). The chunk theorems of
`HigherDimensions.Certificates.cell24` evaluate it by compiled code; `Proof/Certificate.lean`
proves it sound.
-/

namespace Nieuwland.HigherDimensions.cell24.Code

/-- The global data (maps, chamber weights) of every chart kind of the atlas, each computed on its
first use: a closed constant, so compiled code builds the table once per process and every root of
a kind shares its data (`Check.cachedKind`; about 150 ms per root otherwise). -/
def kindTable : Array (Charts.ChartKind × Thunk Check.KindData) :=
  Check.kindCache Proof.chartData normalTables
    ((List.finRange 6).map .polar ++ Proof.chartData.zoomCharts)

/-- Read root `j`'s record and check it against the atlas and the 24-cell's tables
(`Check.checkRoot` with the kind's global data from `kindTable`). -/
def step : Nat → Certificate.Dec Bool :=
  Certificate.recordStep Proof.chartData.atlasRoot fun k b t =>
    Check.checkRootK bodyTables Proof.chartData
      (Check.cachedKind Proof.chartData normalTables kindTable k) k b t

end Nieuwland.HigherDimensions.cell24.Code
