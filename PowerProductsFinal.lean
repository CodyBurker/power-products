import Certs.UpTo
import PowerProducts.W1

/-!
# The Power Products conjecture (final theorem)

`PowerProductConjecture` is defined in `PowerProducts.lean` (the immutable specification):
for every `n ≥ 3`, `Nonempty (Solution n)`.

The proof splits at `n = 5397 / 5398`:
* `3 ≤ n ≤ 5397`: `solution_of_le_5397` (`Certs/UpTo.lean`), the chain of kernel-checked
  per-`n` certificates (`PowerProducts/Certificates/*` for `n ≤ 1000`, `Certs/*` for
  `1001 ≤ n ≤ 5397`);
* `n ≥ 5398`: `power_products_ge_5398` (`PowerProducts/W1.lean`), the general construction.

This module lives in its own Lake library (`PowerProductsFinal`) so that the default target and
`scripts/check.sh` do not have to build the certificate library.
-/

namespace PowerProducts

theorem power_products_proven : PowerProductConjecture := by
  intro n hn
  by_cases h : n ≤ 5397
  · exact solution_of_le_5397 n hn h
  · exact power_products_ge_5398 n (by omega)

end PowerProducts
