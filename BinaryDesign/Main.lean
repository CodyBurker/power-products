import BinaryDesign.Glue
import BinaryDesign.Count
import BinaryDesign.Intervals

/-!
# The binary design: every `n ≥ 4096` has a solution

`binaryTheorem : BinaryTheorem`, i.e. `∀ n, 4096 ≤ n → Nonempty (Solution n)`, from Design L:
* `designL_count`     (Count.lean)     : the exact cell count (`CountSpec`);
* `designL_intervals` (Intervals.lean) : every exponent lies in an atom, a coin, a run, … (`IntervalsSpec`);
* `designL_runCut`    (RunCut.lean)    : every element of a run lies in a quad or the junk;
* `binary_of_specs`   (Glue.lean)      : these give `DesignLOpen n`, hence `PartitionOK`, hence a solution.
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- **Binary design theorem**: every `n ≥ 4096` has a solution of the Power Products problem. -/
theorem binaryTheorem : BinaryTheorem := binary_of_specs designL_count designL_intervals

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.binaryTheorem
