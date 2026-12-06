"""Independent end-to-end test of construct_m3_v2 (auditor). The constructor's own `check` is
NOT used: we verify (i) n pairs, (ii) bases and exponents are exactly 1..2n once each,
(iii) for every prime p, sum b * v_p(a) is equal on both sides.
Usage: e2e.py OUTFILE n1 n2 ...   (one JSON line per n)"""
import sys, os, json, random, time
from multiprocessing import Pool
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
os.chdir(ROOT)
sys.path[:0] = [os.path.join(ROOT, 'research/scratch/m3/proof')]

def spf_table(M):
    s = list(range(M + 1))
    i = 2
    while i * i <= M:
        if s[i] == i:
            for j in range(i * i, M + 1, i):
                if s[j] == j: s[j] = i
        i += 1
    return s
SPF = spf_table(130000)

def fac(a):
    d = {}
    while a > 1:
        p = SPF[a]; d[p] = d.get(p, 0) + 1; a //= p
    return d

def verify(n, L, R):
    if len(L) + len(R) != n: return 'pair count %d' % (len(L) + len(R))
    nums = sorted([x for pr in L + R for x in pr])
    if nums != list(range(1, 2 * n + 1)): return 'not a permutation of 1..2n'
    tot = {}
    for side, sgn in ((L, 1), (R, -1)):
        for a, b in side:
            for p, e in fac(a).items():
                tot[p] = tot.get(p, 0) + sgn * b * e
    bad = {p: v for p, v in tot.items() if v}
    return 'products differ at primes %s' % list(bad)[:5] if bad else None

def one(n):
    import construct_m3_v2 as C
    t = time.time(); st = {}
    try:
        L, R = C.construct(n, st)
        err = verify(n, [tuple(x) for x in L], [tuple(x) for x in R])
    except Exception as e:  # noqa
        err = 'construct raised: ' + repr(e)[:200]
    keep = {k: st.get(k) for k in ('A', 'Atop', 'swap', 'maxgapE', 'leftover', 'patch_used', 'X',
                                    'margin_twins', 'step1_room', 'twinless', 'ladder_sq', 'AB_fam')}
    return dict(n=n, ok=err is None, err=err, t=round(time.time() - t, 2), **keep)

if __name__ == '__main__':
    out = sys.argv[1]; ns = [int(x) for x in sys.argv[2:]]
    with Pool(4) as P, open(out, 'a') as f:
        for r in P.imap(one, ns):
            f.write(json.dumps(r) + '\n'); f.flush()
