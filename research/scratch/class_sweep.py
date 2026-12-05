"""Sweep the solver-free construction with the class scheme (PAIRING = 'class') over every n in
[a, b] with n = shard (mod stride); one line per n, exact check by prime exponent vectors.
Usage: python3 research/scratch/class_sweep.py a b stride shard  >> log
Restartable: pass a = 1 + the last n in the log.
"""
import sys
import time

sys.path.insert(0, 'research/scratch')
sys.path.insert(0, 'scripts')
import explicit_construct as ec  # noqa: E402
from verify import check  # noqa: E402

ec.PAIRING[0] = 'class'
ec.BIG_SPAN[0] = 300
a, b, stride, shard = map(int, sys.argv[1:5])
for n in range(a, b + 1):
    if n % stride != shard:
        continue
    t = time.time()
    try:
        sol, msg = ec.construct(n)
        ok, why = check(n, *sol, 0) if sol else (False, msg)
    except Exception as e:  # noqa: BLE001
        ok, why = False, f"EXC {e!r}"
    st = ec.ROW_STATS[0] or {}
    ec.ROW_STATS[0] = None
    if ok:
        print(n, 'OK', st.get('singles'), st.get('T_single'), st.get('T_pairs'), st.get('max_span'),
              f"{time.time() - t:.1f}s", flush=True)
    else:
        print(n, 'FAIL', str(why)[:300], flush=True)
