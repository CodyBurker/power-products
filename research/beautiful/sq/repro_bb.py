"""Task 1: reproduce the 21 bb02613 failures and the two reported cures (pnum 64, pdown 6).
Uses tiling3_bb.py (verbatim copy of bb02613:research/beautiful/g/tiling3.py)."""
import sys
from tiling3_bb import build, build1, VARIANTS
import tiling3_bb as T
from lite import check, Fail
FAILS = [7541, 8197, 8213, 8245, 8261, 8277, 8501, 8509, 8517, 8533, 8549, 8565, 8581, 8597,
         8629, 8645, 8821, 8917, 8965, 8981, 9013]
from math import isqrt
for n in FAILS:
    N = 2 * n
    out = [n]
    try:
        f, info = build(n); out.append('bb:ok' if check(n, f, False) == 'ok' else 'bb:CHECK')
    except Fail as ex:
        out.append('bb:FAIL')
    # per-variant reasons for pdown 0..5
    why = []
    for k in range(0, 7):
        try:
            f, info = build1(n, {'pdown': k}); why.append(f"pd{k}:{'ok' if check(n,f,False)=='ok' else 'BAD'}(p={info['p']})")
        except Exception as ex:
            why.append(f"pd{k}:{str(ex)[:28]}")
    try:
        f, info = build1(n, {'pnum': 64}); out.append(f"pnum64:{'ok' if check(n,f,False)=='ok' else 'BAD'} p={info['p']}")
    except Exception as ex:
        out.append(f"pnum64:FAIL {ex}")
    print(*out, '|', '; '.join(why), flush=True)
