"""Emit a Lean certificate `Nonempty (Solution n)` from a binary design (all n >= 10, n != 9).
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
for seed in range(int(os.environ.get("SEEDS", "10"))):
    try:
        f, extra, w = construct(n, seed=seed, timeout=10.0)
        break
    except (Fail, AssertionError):
        continue
else:
    sys.exit("no design found for n = %d" % n)
assert verify(n, f, extra).startswith("ok")
f = dict(f)
ey = 0
if extra:
    ey = f.pop(extra)
    if ey < 0:  # put the extra base on the lhs (`true`) side
        f = {x: -e for x, e in f.items()}
        ey = -ey
cols = defaultdict(list)
for x, e in f.items():
    cols[odd(x)].append((v2(x), abs(e), "true" if e > 0 else "false"))
body = ",\n  ".join(
    "(%d, [%s])" % (k, ", ".join("(%d, %d, %s)" % t for t in sorted(es)))
    for k, es in sorted(cols.items()))
if extra:
    proof = (f"⟨{{ lhs := sideList true cols{n} ++ [(3 * {extra // 3}, {ey})], rhs := sideList false cols{n},\n"
             f"      valid := isPermOfRange_of_fastPermCheck (by decide +kernel),\n"
             f"      eqProd := designOK1_balanced {extra // 3} {ey} cols{n} (by decide +kernel) }}⟩")
else:
    proof = (f"⟨{{ lhs := sideList true cols{n}, rhs := sideList false cols{n},\n"
             f"      valid := isPermOfRange_of_fastPermCheck (by decide +kernel),\n"
             f"      eqProd := designOK_balanced cols{n} (by decide +kernel) }}⟩")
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
noncomputable def cols{n} : List Col := [
  {body}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified_binary_{n} : Nonempty (Solution {n}) :=
  {proof}

end PowerProducts.Elegant

#print axioms PowerProducts.Elegant.certified_binary_{n}
""")
print("written", out)
