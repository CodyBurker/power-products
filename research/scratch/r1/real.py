"""R1: run the real proof-variant construction and record the actual quantities behind (E1), (Z).
Usage: python research/scratch/r1/real.py n [n ...]   (one JSON line per n)"""
import json
import sys
import time
from collections import defaultdict
sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch')
import explicit_construct as ec   # noqa: E402
import class_scheme as cs         # noqa: E402
import clean_balance as cb        # noqa: E402
ec.PAIRING[0] = 'class'
ec.ASSIGN[0] = 'proof'
cs.PROOF[0] = True
CAP = {}
_bal = cb.balance_clean
_pair = cs.pair_singletons


def bal(gads, swap):
    CAP['gads'] = gads
    CAP['swap'] = list(swap)
    return _bal(gads, swap)


def pairs_hook(ys):
    out = _pair(ys)
    CAP['epairs'] = out
    CAP['ys'] = list(ys)
    return out


cb.balance_clean = bal
ec.clean_balance = cb
cs.pair_singletons = pairs_hook
BASIS = cb.BASIS


def coef_stats(n):
    gads, swap = CAP['gads'], CAP['swap']
    N = 2 * n
    X = N // 50
    D = defaultdict(list)
    for g, (dv, du, p, q) in enumerate(gads):
        cv, cu = (q, p) if swap[g] else (p, q)
        D[dv].append(cv)
        D[du].append(cu)
    out = {}
    for b in BASIS:
        cs_ = sorted(D[b])
        tot, worst = 0, None
        for c in cs_:
            if c > 2:
                m = (tot + 1) / c
                if worst is None or m < worst[0]:
                    worst = (round(m, 3), c, tot)
            tot += c
        out[str(b)] = dict(n=len(cs_), ones=cs_.count(1), le2=sum(1 for c in cs_ if c <= 2),
                           s210=sum(c for c in cs_ if c <= 210), sX=sum(c for c in cs_ if c <= X),
                           n210=cs_.count(210), mx=cs_[-1], tot=tot, compl_margin=worst)
    allsq = [max(p, q) for (_, _, p, q) in gads]
    nbig = sum(1 for m in allsq if m > X)
    # non-basis residual bound
    nbmax = max(max(c) for d, c in D.items() if d not in BASIS)
    return out, nbig, nbmax


for n in map(int, sys.argv[1:]):
    t0 = time.time()
    CAP.clear()
    sol, msg = ec.construct(n)
    st = dict(ec.ROW_STATS[0] or {})
    rec = dict(n=n, ok=sol is not None, msg=msg, time=round(time.time() - t0, 1))
    rec['cls'] = {k: st.get(k) for k in ('M', 'top', 'pre_holes', 'classes', 'rough', 'singles',
                                         'M_shift', 'even_pairs', 'max_even_D', 'T_single',
                                         'T_pairs', 'T_alone', 'holes', 'max_span',
                                         'class_squares')}
    if 'epairs' in CAP:
        Ds = sorted(b - a for a, b in CAP['epairs'])
        rec['D_q'] = [Ds[0], Ds[len(Ds) // 2], Ds[int(len(Ds) * .9)], Ds[-1]]
    if 'gads' in CAP:
        rec['coef'], rec['nbig'], rec['nb_dir_max'] = coef_stats(n)
        rec['stats'] = {str(k): v for k, v in cb.STATS.items() if k in ('pre_blocks', 'nbig', 'X',
                                                                          'room', 'defect')}
    print(json.dumps(rec), flush=True)
