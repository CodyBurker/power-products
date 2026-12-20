"""SQ: residue classification of the free set (after the families and the square gadget, before
z and the closure).  For each design and n, list the free runs of O (step 2) and V (step 4) with
their position (fraction of N), length parity, the class mod 4 of their even-offset elements,
and where p^2 sits.  Prints the parity vector per n mod 16 (or --mod M).
Usage: python classify.py DESIGN LO HI [--mod M]   DESIGN in near58, leN2, leN2_r1odd, topN, topN_r1odd"""
import sys
from collections import Counter
from math import isqrt
from tiling3_sq import build1
from lite import Fail
from sweep import p_of


def runs(xs, d):
    out = []
    for x in sorted(xs):
        if out and x == out[-1][1] + d:
            out[-1][1] = x
        else:
            out.append([x, x])
    return out


def label(a, b, N, d):
    mid = (a + b) / 2 / N
    if d == 4:
        return 'W'
    if b <= N // 2 + 4:
        return 'R1'
    if mid < 0.70:
        return 'R2'
    if mid < 0.85:
        return 'R3'
    if mid < 0.90:
        return 'Dom'
    return 'R4'


def free_runs(design, n):
    rule = design.split('_')[0]
    opts = {'r1odd': True} if design.endswith('r1odd') else {}
    p = p_of(rule, n)
    tr = {}
    try:
        build1(n, dict(opts, p=p, trace=tr))
    except (Fail, ValueError, IndexError, KeyError):
        pass
    if 'pre' not in tr:
        return None
    N = tr['N']
    e = tr['sigma'] + 2 * tr['a']
    X = set(tr['pre']) - {e, 2 * e, p * p}
    out = []
    for d, xs in ((2, [x for x in X if x % 2]), (4, [x for x in X if x % 2 == 0])):
        for a, b in runs(xs, d):
            L = (b - a) // d + 1
            out.append((label(a, b, N, d), a, L, a % (2 * d)))
    return out, p, tr


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    design, lo, hi = args[0], int(args[1]), int(args[2])
    M = int(sys.argv[sys.argv.index('--mod') + 1]) if '--mod' in sys.argv else 16
    lo += (1 - lo) % 4
    cnt = Counter()
    for n in range(lo, hi + 1, 4):
        r = free_runs(design, n)
        if r is None:
            cnt[(n % M, 'build failed before closure')] += 1
            continue
        rs, p, tr = r
        # merge pieces with the same label: report each piece's parity
        vec = ' '.join(f"{nm}:{L % 2}" for nm, a, L, cl in rs if L > 0)
        cnt[(n % M, f"h={tr['h']} " + vec)] += 1
    for k, v in sorted(cnt.items()):
        print(v, 'n%' + str(M) + '=' + str(k[0]), k[1])
