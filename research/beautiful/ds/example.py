"""Agent DS: print the solution of candidate SS at one n, tile by tile (worked example).

Usage: example.py N [A B]   (square rule p^2 <= A*N/B, default 15/16).  The result is checked
against the original statement (permutation of 1..2n, exact big-integer products)."""
import sys
from ss import build_ss
from build import verify, torque

n = int(sys.argv[1])
a, b = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (15, 16)
lhs, rhs, info = build_ss(n, a, b, even=True)
assert verify(n, lhs, rhs, big=True)
print({k: v for k, v in info.items() if not k.startswith('_')})
print("fixed (base, exponent, side):", info['_fixed'])
tot = 0
for it in sorted(info['_items'], key=lambda it: (it['col'], it['pos'])):
    col = info['_cols'][it['col']]
    cells = col[it['pos']: it['pos'] + len(it['tile'])]
    d = torque(it['tile']) * it['side']
    tot += d
    body = "  ".join(f"{c}^{e}{'L' if s * it['side'] > 0 else 'R'}" for c, (e, s) in zip(cells, it['tile']))
    print(f"column {it['col']:3d}  {it['kind']:6s} D = {d:+5d}   {body}")
print("sum of torques:", tot, "; exact check OK")
