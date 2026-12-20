#!/usr/bin/env python3
"""Sweep driver for rv_construct.build: one line per n, appended and flushed (resumable).
Also asserts CL §4.1's layout table: the free set (before z and the square are removed) equals
R1 ∪ R2 ∪ R3 ∪ domino ∪ R4 ∪ W as tabulated, and every run length formula.

usage: rv_sweep.py OUT lo hi            (every n in [lo, hi])
       rv_sweep.py OUT --random K MAX SEED   (K random n in [5398, MAX], all classes)
       rv_sweep.py OUT --list FILE            (the n listed in FILE)
"""
import sys, time, random
import rv_construct as R

def table_check(n):
    P = R.params(n)
    N, sig, tau, a, c, h, io, eps = P['N'], P['sigma'], P['tau'], P['a'], P['c'], P['h'], P['iota'], P['eps']
    F, H, y0, x0, th, tt = P['F'], P['H'], P['y0'], P['x0'], P['theta'], P['tt']
    bl = 3 * sig + 2 * a - 2
    runs = {
        'R1': (tau - 4 * io - 2 * c - 2 * h + 2, tau + 2 * h, 2, c + 2 * h + 2 * io),
        'R2': (tau + 2 * c + 2 * h + 2, y0 - 2, 2, sig + 2 * a + 2 * eps - (tau + 3) // 2 - c - h - tt),
        'R3': (y0 + 8 * H, bl - 2, 2, (sig - 1) // 2 - a - 2 * eps - 4 * H + tt),
        'dom': (3 * sig + 4 * a - 2 * F - 2, 3 * sig + 4 * a - 2 * F, 2, 2),
        'R4': (3 * sig + 4 * a + 2, N - 1 - 2 * th, 2, (N - 3 * sig - 1) // 2 - 2 * a - th),
        'W': (x0 + 8 * H, 2 * tau - 4 * io - 4 * c, 4, c + h + io - 2 * H),
    }
    pred = set()
    lens = {}
    for k, (lo, hi, st, ln) in runs.items():
        R.need((hi - lo) // st + 1 == ln, f"table length formula {k}")
        R.need(ln >= 0, f"table: {k} negative")
        pred |= set(range(lo, hi + 1, st))
        lens[k] = ln
    # actual free set from the families
    tiles, fp = R.families(P)
    used = set(x for _, tl in tiles for x, _ in tl) | set(x for f in fp for x in f)
    if eps:
        used |= {P['e'], 2 * P['e']}
    if th and P['r8'] != 2:
        used.add(N - 1)          # z = N-1 (classes 1, 4, 7); the 1-triple's N-1 is in tiles
    O, V = R.exponent_chains(N)
    free = set(x for x in O + V if x not in used)
    R.need(free == pred, f"layout table differs from families: {sorted(free ^ pred)[:6]}")
    return lens

def one(n):
    t0 = time.time()
    try:
        lens = table_check(n)
        P, info, st = R.build(n, bigint=(n <= 330))
        return (f"{n} {n % 8} OK h={P['h']} t={P['tt']} c={P['c']} a={P['a']} m={P['m']} F={P['F']} H={P['H']} "
                f"R1={lens['R1']} R2={lens['R2']} R3={lens['R3']} R4={lens['R4']} W={lens['W']} "
                f"K={st['K']} recut={info['recut']} window={int(info['window'])} hole={int(bool(info['holepairs']))} "
                f"switch={int(st['switched'])} gmargin={st['greedy_margin']} resid={st['residual']} "
                f"time={time.time() - t0:.2f}")
    except R.Fail as ex:
        return f"{n} {n % 8} FAIL {ex}"

if __name__ == '__main__':
    out = sys.argv[1]
    if sys.argv[2] == '--random':
        K, MX, seed = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        rng = random.Random(seed)
        ns = []
        for i in range(K):
            r = i % 8
            x = rng.randrange(5398, MX + 1)
            ns.append(x - x % 8 + r if x - x % 8 + r >= 5398 else x - x % 8 + r + 8)
    elif sys.argv[2] == '--list':
        ns = [int(x) for x in open(sys.argv[3]).read().split()]
    else:
        ns = range(int(sys.argv[2]), int(sys.argv[3]) + 1)
    done = set()
    try:
        with open(out) as f:
            for line in f:
                if line.strip() and not line.startswith('#'):
                    done.add(int(line.split()[0]))
    except FileNotFoundError:
        pass
    with open(out, 'a') as f:
        for n in ns:
            if n in done:
                continue
            f.write(one(n) + "\n")
            f.flush()
