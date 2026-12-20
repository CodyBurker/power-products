"""Agent DS: margins of candidate SS (from the builder's own layout data), and how often each
parity device is used.  margins.py LO HI STEP"""
import sys
from ss import build_ss
from build import verify, Fail

lo, hi, step = (int(x) for x in sys.argv[1:4])
mins = {}
use = dict(hprime=0, d=0, window=0, hole_pair=0, n=0)
def upd(k, v, n):
    if k not in mins or v < mins[k][0]:
        mins[k] = (v, n)
for n in range(lo, hi + 1, step):
    lhs, rhs, i = build_ss(n, even=True)
    assert verify(n, lhs, rhs)
    N = 2 * n
    use['n'] += 1
    use['hprime'] += i['hp']
    use['d'] += (i['delta'] != i['Ts'])
    use['window'] += i['window'] is not None
    use['hole_pair'] += bool(i['hole_pair'])
    W1 = [r for r in i['free_V'] if r[0] < i['v0']]
    W2 = [r for r in i['free_V'] if r[0] > i['v0']]
    A = [r for r in i['free_O'] if r[1] == i['y0'] - 2]
    upd('W2 free elements (top V-run, after z)', sum(r[2] for r in W2), n)
    upd('V-dominoes of W1 minus H', sum(r[2] for r in W1) // 2 - i['H'], n)
    upd('AP blocks of gap A minus H', A[0][2] // 4 - i['H'], n)
    upd('top O-gap B: elements above the y-run', (N - 1 - (i['y0'] + 2 * i['F'])) // 2 + 1, n)
    upd('y-run above the X block (gap A = delta)', A[0][2], n)
    if i['p']:
        q = i['p'] ** 2
        upd('square: (p^2 - top of y-run)/2', (q - (i['y0'] + 2 * i['F'] - 2)) // 2, n)
        upd('square: (bottom of W2 - p^2)/2', (W2[0][0] - q) // 2, n)
    upd('coins K', i['bank'], n)
    upd('bank reach 10K minus |greedy residual|', i['cap'] - abs(i['residual']), n)
for k, (v, n) in mins.items():
    print(f"{k:45s} min {v:6d} at n = {n}")
print("devices used (count of n):", use)
print(f"range {lo}..{hi} step {step}; COMPLETED")
