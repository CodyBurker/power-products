"""SQ: with h making R1 odd (r1odd), try EVERY odd square in R1 (not just the largest <= n).
Records per n: #squares in R1, #ok, offset parities, swap used, and the residue rho mod 4
(rho = bottom of R1) to test: offset parity of p^2 in R1 = [rho = 3 mod 4] for every square.
Usage: python allsq.py LO HI STEP [--out FILE]"""
import sys
from math import isqrt
from tiling3_sq import build1
from lite import check, Fail
args = [a for a in sys.argv[1:] if not a.startswith('--')]
lo, hi, step = int(args[0]), int(args[1]), int(args[2])
out = open(sys.argv[sys.argv.index('--out') + 1], 'a') if '--out' in sys.argv else None
lo += (1 - lo) % 4
step += (-step) % 4 or 0
tot_sq = tot_ok = 0
for n in range(lo, hi + 1, step):
    N = 2 * n
    q0 = isqrt(n); q0 -= 1 - q0 % 2
    tr = {}
    try:
        build1(n, {'p': q0, 'r1odd': True, 'trace': tr})
    except Exception:
        pass
    if 'c' not in tr:
        continue
    rho = tr['tau'] - 2 * tr['c'] - 2 * tr['h'] + 2
    top = tr['tau'] + 2 * tr['h']
    ps = [q for q in range(3, isqrt(N) + 1, 2) if rho <= q * q <= top]
    res = []
    for q in ps:
        tq = {}
        try:
            f, info = build1(n, {'p': q, 'r1odd': True, 'trace': tq})
            st = check(n, f, False)
            res.append((q, (q * q - rho) // 2 % 2, info['swap'], info['repairs'], st))
        except (Fail, ValueError, IndexError, KeyError) as ex:
            res.append((q, (q * q - rho) // 2 % 2, None, None, 'FAIL ' + str(ex)[:40]))
    nok = sum(r[4] == 'ok' for r in res)
    tot_sq += len(res); tot_ok += nok
    offs = sorted(set(r[1] for r in res))
    line = f"{n} rho%4={rho % 4} squares_in_R1={len(res)} ok={nok} offpar={offs} swaps={sorted(set(r[2] for r in res if r[2] is not None))} " + \
        ' '.join(f"{r[0]}:{r[4][:4]}" for r in res if r[4] != 'ok')
    print(line, flush=True)
    if out:
        out.write(line + '\n'); out.flush()
print(f"# total squares tried {tot_sq}, ok {tot_ok}")
if out:
    out.write(f"# [{lo},{hi}] step {step}: squares tried {tot_sq}, ok {tot_ok}\n")
