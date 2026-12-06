"""Scan n in [a, b] (layout only, m3_layout = Python copy of Lean layout) for E gaps > 10;
also check Lemma 2/3 facts independently: E subset [ceil(A/6), hi]; (Atop, hi] subset E;
every rough of (A/6, A] in E except k' ; consecutive gaps <= 10 except one <= 20 straddling k'."""
import sys, os
from math import gcd
from multiprocessing import Pool
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
os.chdir(ROOT)
sys.path[:0] = ['research/scratch/m3', 'scripts', 'research/scratch', 'research/scratch/m1']

def one(n):
    from m3_layout import layout
    L = layout(n)
    A, Atop, E, hi = L['A'], L['Atop'], L['E'], L['hi']
    Es = sorted(E)
    errs = []
    a6 = -(-A // 6)
    if Es[0] < a6 or Es[-1] > hi: errs.append('range')
    if any(x not in E for x in range(Atop + 1, hi + 1)): errs.append('top not full')
    missing_rough = [x for x in range(A // 6 + 1, A + 1) if gcd(x, 210) == 1 and x not in E]
    if len(missing_rough) > 1: errs.append('missing roughs %s' % missing_rough[:5])
    missing_top = [x for x in range(A + 1, hi + 1) if x not in E]
    if len(missing_top) > 1 or (missing_top and missing_top[0] != Atop): errs.append('missing above A %s' % missing_top)
    big = [(a, b) for a, b in zip(Es, Es[1:]) if b - a > 10]
    if len(big) > 1 or any(b - a > 20 for a, b in big): errs.append('gaps %s' % big)
    if big and not (missing_rough and big[0][0] < missing_rough[0] < big[0][1]): errs.append('big gap not around kprime')
    return n, A, Atop != A, [b - a for a, b in big], missing_rough, errs

if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    with Pool(4) as P:
        for n, A, sw, big, mr, errs in P.imap(one, range(a, b + 1), chunksize=50):
            if big or errs:
                print(n, A, sw, big, mr, errs, flush=True)
    print('done', a, b, flush=True)
