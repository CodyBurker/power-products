"""SQ: Tiling v3.1 (G, c6ad912) with EVERY odd square p^2 inside Q1(p) in place of G's choice;
full build + exact check (lite.check).  Usage: python allsq31.py LO HI STEP [--out FILE] [--maxsq K]
(K: at most K squares per n, spread evenly over Q1)."""
import sys
from math import isqrt
from tiling31_sq import build
from lite import check, Fail
from window import base_counts, q1
args = [a for a in sys.argv[1:] if not a.startswith('--')]
lo, hi, step = int(args[0]), int(args[1]), int(args[2])
K = int(sys.argv[sys.argv.index('--maxsq') + 1]) if '--maxsq' in sys.argv else 10 ** 9
out = open(sys.argv[sys.argv.index('--out') + 1], 'a') if '--out' in sys.argv else None
lo += (1 - lo) % 4
tried = ok = 0
for n in range(lo, hi + 1, step):
    if n % 4 != 1:
        continue
    N = 2 * n
    m0, H0 = base_counts(N)
    ps = []
    p = isqrt(N * 6 // 10) | 1
    while p * p <= 4 * N // 5:
        b, t = q1(N, m0, H0, p)
        if b < p * p < t:
            ps.append(p)
        p += 2
    if len(ps) > K:
        ps = [ps[round(i * (len(ps) - 1) / (K - 1))] for i in range(K)]
    bad = []
    for p in ps:
        tried += 1
        try:
            f, info = build(n, {'p': p})
            st = check(n, f, False)
        except (Fail, StopIteration, ValueError, IndexError) as ex:
            st = f"{type(ex).__name__}: {ex}"
        if st == 'ok':
            ok += 1
        else:
            bad.append((p, st))
    line = f"{n} squares_in_Q1={len(ps)} tried={len(ps)} bad={bad}"
    print(line, flush=True)
    if out:
        out.write(line + '\n'); out.flush()
summ = f"# [{lo},{hi}] step {step}: squares tried {tried}, ok {ok}"
print(summ)
if out:
    out.write(summ + '\n')
