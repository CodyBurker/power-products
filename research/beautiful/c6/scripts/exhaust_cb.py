"""C6: all COLUMN-BALANCED solutions for small n (every odd column m >= 3 cancels on its own).
By Lemma R (LEAN: bases_in_frame_of_columnBalanced) their bases lie in the frame, so the base set is
the frame minus d cells (d = 0 or 1).  Enumerates them all (up to exchanging the sides) and reports
which frame cell is the exponent, and what sits on the cell 1.  Usage: exhaust_cb.py n
"""
import sys
from itertools import combinations
from collections import Counter

def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x

def v2(x):
    k = 0
    while x % 2 == 0:
        x //= 2; k += 1
    return k

def main(n):
    N = 2 * n
    frame = [x for x in range(1, N + 1) if 4 * oddpart(x) <= N]
    d = len(frame) - n
    if d < 0:
        print(f"n = {n}: d = -1, no column-balanced solution (LEAN)"); return
    stats = Counter()
    total = 0
    for out in combinations(frame, d):
        B = [x for x in frame if x not in out]
        E = [x for x in range(1, N + 1) if x not in B]
        cols = {}
        for b in B:
            cols.setdefault(oddpart(b), []).append(b)
        if any(len(c) < 3 for m, c in cols.items() if m >= 3):
            continue
        order = [b for m in sorted(cols, reverse=True) for b in cols[m]]   # column 1 last
        last = {}
        for i, b in enumerate(order):
            last[oddpart(b)] = i
        used = [False] * n
        csum = Counter()
        tor = 0
        assign = [None] * n
        def dfs(i):
            nonlocal tor, total
            if i == n:
                if tor == 0:
                    total += 1
                    on1 = [e for (b, e, sg) in assign if b == 1]
                    stats[(out, tuple(on1))] += 1
                return
            b = order[i]
            m = oddpart(b); lv = v2(b)
            for j in range(n):
                if used[j]:
                    continue
                e = E[j]
                for sg in ((1,) if i == 0 else (1, -1)):
                    csum[m] += sg * e
                    tor += sg * lv * e
                    if not (last[m] == i and m >= 3 and csum[m] != 0):
                        used[j] = True
                        assign[i] = (b, e, sg)
                        dfs(i + 1)
                        used[j] = False
                    csum[m] -= sg * e
                    tor -= sg * lv * e
        dfs(0)
    print(f"n = {n}: d = {d}; {total} column-balanced solutions (up to exchanging sides)")
    by_out = Counter()
    for (out, on1), k in stats.items():
        by_out[out] += k
    for out, k in sorted(by_out.items(), key=lambda kv: -kv[1]):
        print(f"  frame cell(s) used as exponent: {out}: {k}")
    print("COMPLETED", n)

if __name__ == "__main__":
    main(int(sys.argv[1]))
