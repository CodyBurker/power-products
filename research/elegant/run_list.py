"""Run binary_families.construct (with seed retries) on a list of n given as arguments or a range."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from binary_families import construct, verify, Fail

args = sys.argv[1:]
if len(args) == 2 and args[0].startswith("range:"):
    ns = list(range(int(args[0][6:]), int(args[1]) + 1))
else:
    ns = [int(a) for a in args]
fails = []
for n in ns:
    r = "FAIL"
    for seed in range(6):
        try:
            f, extra, w = construct(n, seed=seed, timeout=10.0)
            r = verify(n, f, extra) + " window=%d seed=%d" % (w, seed)
            break
        except (Fail, AssertionError) as e:
            r = "FAIL " + str(e)
    if not r.startswith("ok"):
        fails.append(n)
    print(n, r, flush=True)
print("fails:", fails)
