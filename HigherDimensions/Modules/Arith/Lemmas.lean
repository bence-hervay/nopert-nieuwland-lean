import HigherDimensions.Modules.Arith.LayoutLemmas
import HigherDimensions.Modules.Arith.PolyLemmas
import HigherDimensions.Modules.Arith.Bounds
import HigherDimensions.Modules.Arith.Division

/-!
# Soundness of the exact arithmetic engine

Every operation of `Code/Dyadic.lean`, `Code/Layout.lean` and `Code/Poly.lean` that the checks use,
stated through its value (`Dy.val`, `Poly.eval`; `Eval.lean`):

* `LayoutLemmas`: folds, `build3`, scatters, remaps and the split of a polynomial at one variable;
* `PolyLemmas`: ring operations, linear combinations, substitutions, division by `z_i ^ k`;
* `Bounds`: upper and lower bounds on the cube and on boxes with radius variables;
* `Division`: the identity theorem behind `lowZero` (`lowZero_one_iff`).

The fixed-point engine of `Code/Ball.lean` has its own umbrella, `BallLemmas` (not used by the
proof).
-/
