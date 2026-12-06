"""Probe: sizes distribution, true completeness, and 4m+4 versus 2h for E1 layouts."""
import sys
from collections import Counter
import check_e1 as C, lean_defs as LD, e1_uniform as U


def complete(sizes):
    """None if every d <= 1 + (sum of strictly smaller sizes); else the first (d, sum_below)."""
    c = Counter(sizes)
    below = 0
    for d in sorted(c):
        if d > 1 + below:
            return (d, below)
        below += d * c[d]
    return None


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        try:
            L, t1, info = C.to_layout(n)
        except U.Fail as ex:
            print(n, "FAIL", ex)
            continue
        sizes = LD.layoutSizes(n, L)
        c = Counter(sizes)
        print(n, n % 4, "m(4s)", c[4], "4m+4", 4 * c[4] + 4, "2h", 2 * info['h'],
              "count(2h)", c[2 * info['h']], "ratio", round((4 * c[4] + 4) / (2 * info['h']), 3),
              "complete_gap", complete(sizes), "top", c.most_common(6), "need", info['need'],
              "natjunk", info['natjunk'], flush=True)
