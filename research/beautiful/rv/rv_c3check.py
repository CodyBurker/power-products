#!/usr/bin/env python3
"""RV: exact Lemma C3 errors and CL §4.4's stated bounds vs exact values, every even N in a range."""
import sys, math
import rv_threshold as T
lo, hi = int(sys.argv[1]), int(sys.argv[2])
mx = {'m': (0, 0), 'F': (0, 0), 'H': (0, 0)}
viol = {}
for N in range(lo, hi + 1, 2):
    q, ob = T.quantities(N // 2)
    l = T.lam(N)
    for k, d in (('m', 12), ('F', 60), ('H', 120)):
        e = abs(q[k] - N / d) / l
        if e > mx[k][0]:
            mx[k] = (e, N)
    zV = q['zV']
    cl = {'c>=': q['c'] - (N/24 - l - 4), 'c<=': (N/24 + l + 2) - q['c'],
          'a>=': q['a'] - (N/24 - 2*l - 3), 'a<=': (N/24 + 2*l + 4) - q['a'],
          'W-1>=': q['W'] - 1 - (N/40 - 3*l - 5), 'a-F>=': q['a'] - q['F'] - (N/40 - 3*l - 3),
          'R2>=': q['R2'] - (N/24 - 5*l - 12), 'R3>=': q['R3'] - (N/20 - 6*l - 6),
          'R4>=': q['R4'] - (N/24 - 4*l - 13), 'S>=': q['S'] - (N/8 - 0.5)}
    for k, v in cl.items():
        if v < 0:
            viol.setdefault(k, []).append(N)
print(f"# N in [{lo},{hi}]: max |count - density*N| / (0.5 log2 N + 3):", {k: (round(v[0], 3), v[1]) for k, v in mx.items()})
print("# CL §4.4 stated bounds violated:", {k: (len(v), v[:5]) for k, v in viol.items()} or "none")
