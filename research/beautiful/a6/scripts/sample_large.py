"""Agent A6: the ANTIPODE builder on sparse large n (exact check by build_n.verify).
usage: sample_large.py [antipode|antipode7]   (fixed list: 16 consecutive n at 1e5, 8 at 1e6, 304 pseudo-random n in
(20000, 400000) from a fixed linear congruential sequence)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib
MOD = sys.argv[1] if len(sys.argv) > 1 else 'antipode'      # 'antipode' or 'antipode7'
_m = importlib.import_module(MOD)
build, Fail = _m.build, _m.Fail
from build_n import verify

ns = list(range(100000, 100016)) + list(range(1000000, 1000008))
x = 12345
for _ in range(304):
    x = (1103515245 * x + 12345) % (2 ** 31)
    ns.append(20001 + x % 380000)
fails = []
for i, n in enumerate(ns):
    try:
        lhs, rhs, info = build(n)
        if not verify(n, lhs, rhs):
            raise Fail("CHECK FAILED")
    except Fail as ex:
        fails.append(n)
        print(n, n % 8, "FAIL", ex, flush=True)
    if (i + 1) % 40 == 0:
        print(f"... {i + 1} of {len(ns)} done, {len(fails)} failures", flush=True)
print(f"sample_large [{MOD}]: {len(ns)} values of n (max {max(ns)}), {len(ns) - len(fails)} ok, {len(fails)} failures")
