#!/usr/bin/env python3
"""
Section 4: reproduce the construction's A exactly.

Gadget max cells are m*k with m = max(tau) a tile maximum and k 7-rough.  No two gadgets share a
cell (7-smooth part is unique), and tile maxima are distinct (patch < 6000 < T0), so the gadget max
cells form a SET, and  G(A) = #{max cells <= A}.  A_n is the G-th smallest, G = (n - core)/4.

We sieve all gadget max cells up to LIMIT, then read off A_n for every n.
"""
import json, math
from bisect import bisect_right

HERE = "/home/cody/pp-indep/verify-capacity"
PATCH = json.load(open(HERE + "/inputs/hybrid_S1000.json"))
PTILES = [tuple(t) for t in PATCH["tiles"]]
CORES = json.load(open(HERE + "/inputs/cores.json"))
R = {}

LIMIT = 5_000_001

def t0_bases(lo, hi):
    out, p4 = [], 1
    while p4 <= hi:
        p9 = 1
        while p4 * p9 <= hi:
            p5 = 1
            while p4 * p9 * p5 <= hi:
                p7 = 1
                while p4 * p9 * p5 * p7 <= hi:
                    s = p4 * p9 * p5 * p7
                    if s > lo: out.append(s)
                    p7 *= 7
                p5 *= 5
            p9 *= 9
        p4 *= 4
    return sorted(set(out))

# 7-rough numbers up to LIMIT/6 (needed for the smallest tile max, m = 6)
KMAX = LIMIT // 6
rough = [k for k in range(1, KMAX + 1) if math.gcd(k, 210) == 1]

tilemax = [max(t) for t in PTILES] + [6 * s for s in t0_bases(1000, LIMIT // 6)]
tilemax = [m for m in tilemax if m <= LIMIT]
tilemax.sort()
assert len(set(tilemax)) == len(tilemax), "tile maxima not distinct"

marks = bytearray(LIMIT + 1)
for m in tilemax:
    for k in rough:
        v = m * k
        if v > LIMIT: break
        marks[v] = 1
cells = [i for i in range(6, LIMIT + 1) if marks[i]]
R["sieve"] = {"LIMIT": LIMIT, "n_tilemax": len(tilemax), "n_gadget_max_cells": len(cells),
              "last_cell": cells[-1]}

def core_size(n):
    e = CORES[str(n % 4)]
    return 4 * e["t"] + e["j"]

def A_of(n, use_core=True):
    c = core_size(n) if use_core else 0
    G = (n - c) // 4
    return cells[G - 1]

# ---- claimed ranges -------------------------------------------------------
ranges = [(1000, 6000), (6000, 100000), (100000, 500000), (500000, 2000000)]
tab = []
for (lo, hi) in ranges:
    best_ratio = (9, None); best_abs = (10**18, None)
    for n in range(lo, hi + 1):
        A = A_of(n)
        j = CORES[str(n % 4)]["j"]
        I = 2 * n - A - j              # (A,N] minus the j core tops (assumed > A)
        if I / (2 * n) < best_ratio[0]: best_ratio = (I / (2 * n), n)
        if I < best_abs[0]: best_abs = (I, n)
    tab.append({"range": [lo, hi], "min_I_over_N": best_ratio[0], "at_n": best_ratio[1],
                "min_I": best_abs[0], "min_I_at_n": best_abs[1]})
R["ranges_core_4t_plus_j"] = tab

# same, ignoring the core entirely (c = 0, j = 0) -- the pure (N-A)/N quantity
tab2 = []
for (lo, hi) in ranges:
    best_ratio = (9, None); best_abs = (10**18, None)
    for n in range(lo, hi + 1):
        A = A_of(n, use_core=False)
        I = 2 * n - A
        if I / (2 * n) < best_ratio[0]: best_ratio = (I / (2 * n), n)
        if I < best_abs[0]: best_abs = (I, n)
    tab2.append({"range": [lo, hi], "min_I_over_N": best_ratio[0], "at_n": best_ratio[1],
                 "min_I": best_abs[0], "min_I_at_n": best_abs[1]})
R["ranges_no_core"] = tab2

# ---- A/N over the whole computed range (this is the c_I question) ---------
worst = (0, None); worst_small = (0, None); amin = (2, None)
for n in range(1000, 2000001):
    A = A_of(n)
    r = A / (2 * n)
    if r > worst[0]: worst = (r, n)
    if n <= 6000 and r > worst_small[0]: worst_small = (r, n)
    if r < amin[0]: amin = (r, n)
R["A_over_N"] = {"max_over_n_ge_1000": worst, "max_over_1000_to_6000": worst_small,
                 "min_over_range": amin}
R["A_over_N"]["sample"] = [{"n": n, "A": A_of(n), "A_over_N": A_of(n) / (2 * n)}
                           for n in [1000, 1200, 2000, 3000, 4000, 5000, 6000, 10**4, 3*10**4,
                                     10**5, 3*10**5, 10**6, 2*10**6]]
# count how often A/N exceeds 0.965 and 0.955
for thr in (0.965, 0.96, 0.955, 0.95):
    bad = [n for n in range(1000, 2000001) if A_of(n) / (2 * n) > thr]
    R["A_over_N"][f"count_n_with_A/N>{thr}"] = {"count": len(bad),
                                                "first": bad[:5], "last": bad[-5:]}

json.dump(R, open(HERE + "/results_sec4.json", "w"), indent=1)
print(json.dumps(R, indent=1))
