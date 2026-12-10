import HigherDimensions.Modules.Arith.BallBasic
import HigherDimensions.Modules.Arith.BallBounds
import HigherDimensions.Modules.Arith.BallScatter
import HigherDimensions.Modules.Arith.BallMaps
import HigherDimensions.Modules.Arith.BallLin
import HigherDimensions.Modules.Arith.BallMul

/-!
# Soundness of the fixed-point engine

Every operation of `Code/Ball.lean`, stated through `Ball.Holds` (a ball holds a function `f` of
the variables when some real coefficient vector in the ball evaluates to `f`): an operation that
returns `some` holds the exact result of its arguments' functions, in the layout of the exact
engine. Kernel-checked, no `sorry`.

* `BallBasic`: words, `Holds`, `ofPolyAt`/`ofPoly`, `coarsen`, `reduce`;
* `BallBounds`: `upper`, `lower`, `crudeUpper`, `dropBelow`;
* `BallScatter`: the accumulating loops and `scatter_holds`;
* `BallMaps`: `fibreMap`, `halfShift`, `shiftVar`;
* `BallLin`: `lin`, `add`, `sub`, `scale`;
* `BallMul`: `mul`, `shiftAll`, `neg`.
-/
