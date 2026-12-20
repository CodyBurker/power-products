"""SQ sweep: fixed square rules, NO fallback (h by G's base rule, no pk/pdown/onev variants
for the square; the closure search inside build1 is G's, unchanged).
Usage: python sweep.py RULE LO HI [STEP] [--out FILE]
Rules (p odd, 4p^2 > N, p^2 <= N):
  near58 : odd square nearest 5N/8 (G head, base)
  le58   : largest p with p^2 <= 5N/8 (bb02613, pdown 0)
  leN2   : largest p with p^2 <= N/2 = n (reviewer's pnum 64)
  topN   : largest p with p^2 <= N
  gtN2   : smallest p with p^2 > n
Each line: n rule p p2/N where(run) L off  status reason
"""
import sys, time
from math import isqrt
from tiling3_sq import build1
from lite import check, Fail


def p_of(rule, n):
    N = 2 * n
    ps = [q for q in range(3, isqrt(N) + 1, 2) if 4 * q * q > N]
    if rule == 'near58':
        return min(ps, key=lambda q: (abs(8 * q * q - 5 * N), q))
    if rule == 'le58':
        return max(q for q in ps if 8 * q * q <= 5 * N)
    if rule == 'leN2':
        return max(q for q in ps if q * q <= n)
    if rule == 'topN':
        return max(ps)
    if rule == 'gtN2':
        return min(q for q in ps if q * q > n)
    raise ValueError(rule)


def locate(tr, x):
    """run of the pre-square free O set containing x: (name, start, length, offset)"""
    if not tr or 'pre' not in tr:
        return ('?', 0, 0, -1)
    O = [y for y in tr['pre'] if y % 2]
    runs = []
    for y in O:
        if runs and y == runs[-1][1] + 2:
            runs[-1][1] = y
        else:
            runs.append([y, y])
    N = tr['N']
    for a, b in runs:
        if a <= x <= b:
            L = (b - a) // 2 + 1
            mid = (a + b) / 2 / N
            name = 'R1' if b <= N // 2 + 4 else 'R2' if mid < 0.70 else 'R3' if mid < 0.85 else 'R4'
            return (name, a, L, (x - a) // 2)
    return ('used', 0, 0, -1)


def run1(rule, n, opts=None):
    p = p_of(rule, n)
    tr = {}
    o = dict(opts or {}); o.update(p=p, trace=tr)
    try:
        f, info = build1(n, o)
        st = check(n, f, False)
        reason = '' if st == 'ok' else 'CHECK ' + st
        st = 'ok' if st == 'ok' else 'FAIL'
    except (Fail, ValueError, IndexError, KeyError) as ex:
        st, reason = 'FAIL', f"{type(ex).__name__}: {ex}"
    loc = locate(tr, p * p)
    return p, st, reason, loc, tr


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    rule, lo, hi = args[0], int(args[1]), int(args[2])
    step = int(args[3]) if len(args) > 3 else 4
    opts = {'r1odd': True} if '--r1odd' in sys.argv else {}
    out = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else None
    fh = open(out, 'a') if out else None
    lo += (1 - lo) % 4
    nf = tot = 0
    t0 = time.time()
    for n in range(lo, hi + 1, step):
        p, st, reason, loc, tr = run1(rule, n, opts)
        tot += 1
        line = f"{n} {rule} p={p} {p*p/(2*n):.4f} {loc[0]} L={loc[2]} off={loc[3]} h={tr.get('h')} c={tr.get('c')} {st} {reason}"
        if st != 'ok':
            nf += 1
            print(line, flush=True)
        if fh:
            fh.write(line + '\n'); fh.flush()
    print(f"# {rule} n=1 mod 4 in [{lo},{hi}] step {step}: {tot} built, {nf} failures, {time.time()-t0:.0f}s", flush=True)
    if fh:
        fh.write(f"# {rule} [{lo},{hi}] step {step}: {tot} built, {nf} failures\n")
