"""R1: (Z) components at sample n (z_check.check internals re-derived, printing every term)."""
import sys
from collections import defaultdict
sys.path.insert(0, 'research/scratch')
import capacity_check as cc
import singleton_count as sc
import z_check as zc

a, b, step = map(int, sys.argv[1:4])
ns, Aarr, Iarr = cc.all_n(b + 10)
types = zc.tile_types(int(Aarr[b - 4]) + 10)
for n in range(a, b + 1, step):
    A, I = int(Aarr[n - 4]), int(Iarr[n - 4])
    N = 2 * n
    X = N // 50
    ok, bad, m, nbf, Rf = zc.check(n, A, I, types)
    caps = defaultdict(int)
    for mm, k in types:
        if mm <= A:
            caps[k] += cc.phi(A // mm)
    G = sum(caps.values())
    AB = [k for k in caps if k[0] in zc.B and k[1] in zc.B]
    blocks = (I - 12 - 7 * zc.HOLES) // 4 - 1
    Sid = sc.singletons(A)[0]
    parts = {}
    nb = zc.nbig_bound(A, X, Sid + 201, parts)
    rows = 0
    for r in zc.RES:
        cnt = (A - r) // 210 - (A // 6 - r) // 210 if A >= r else 0
        rows += max(0, cnt) // 2
    S = Sid + 201
    p210 = rows - (3 * (S + 18) + 1) // 2 - 24
    W = (p210 - 1) // 2 - A // 211 - 1
    print(f"n={n} A={A} I={I} G={G} K={len(caps)} X={X} blocks={blocks} needP={8+210*len(AB)} "
          f"ABcaps={[caps[k] for k in AB]} nb={nb} {parts} rows210={rows} p210={p210} W={W} "
          f"W_ideal={(rows-1)//2} margin={m:.3f} ok={ok}", flush=True)
    for x in bad:
        print('   ', x)
