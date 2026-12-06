"""Emit a Lean certificate `Nonempty (Solution n)` from a binary design (n not = 1 mod 4).
The check is linear: `designOK` (column sums, 2-adic sum) and `fastPermCheck`.
Usage: emit_lean.py n out.lean"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
from binary_families import construct, verify, Fail
from binary_residual import odd, v2

n = int(sys.argv[1])
out = sys.argv[2]
assert n % 4 != 1
for seed in range(10):
    try:
        f, extra, w = construct(n, seed=seed, timeout=10.0)
        break
    except (Fail, AssertionError):
        continue
assert verify(n, f, extra).startswith("ok")
cols = defaultdict(list)
for x, e in f.items():
    cols[odd(x)].append((v2(x), abs(e), "true" if e > 0 else "false"))
body = ",\n  ".join(
    "(%d, [%s])" % (k, ", ".join("(%d, %d, %s)" % t for t in sorted(es)))
    for k, es in sorted(cols.items()))
with open(out, "w") as fh:
    fh.write(f"""import PowerProducts.Basic
import PowerProducts.CubeCert
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
""")
    fh.write(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "Binary.lean")).read()
             .split("namespace PowerProducts.Elegant", 1)[1].rsplit("end PowerProducts.Elegant", 1)[0]
             .join(["namespace PowerProducts.Elegant\n", "\n"]))
    fh.write(f"""
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cols{n} : List Col := [
  {body}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_binary_{n} : Nonempty (Solution {n}) :=
  ⟨{{ lhs := sideList true cols{n}, rhs := sideList false cols{n},
      valid := isPermOfRange_of_fastPermCheck (by decide),
      eqProd := designOK_balanced cols{n} (by decide) }}⟩

end PowerProducts.Elegant
""")
print("written", out)
