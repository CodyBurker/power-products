"""B6: read the Free Sixes inventory (build.py, free6=True) as families and print, per n, the
family sizes, their parities and the irregular quads."""
import sys
from itertools import permutations
from collections import Counter
import build as B

def inventory(n):
    lhs, rhs, info = B.build(n, free6=True)
    fam = dict(slide=[], fold=[], one=[], five=[], six=[], coin=[], quad=[])
    for it in info['items']:
        t = it['tile']
        ex = sorted(e for e, _ in t)
        k = it['kind']
        if k == 'triple':
            if ex[0] == 1:
                fam['one'].append(ex)
            else:
                # even member is the sum (slide) or a summand (fold)
                ev = [e for e in ex if e % 2 == 0][0]
                fam['slide' if ev == ex[2] else 'fold'].append(ex)
        elif k in ('five', 'six', 'coin', 'quad'):
            fam[k].append(ex)
    return fam, info

def quad_orders(ex):
    """all torques of the quad {a, d | b, c} (a<b<=c<d)"""
    a, b, c, d = ex
    ent = [a, -b, -c, d]
    return sorted(set(abs(sum(j * e for j, e in enumerate(p))) for p in permutations(ent)))

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    par = Counter()
    nq = Counter()
    for n in range(lo, hi + 1):
        try:
            fam, info = inventory(n)
        except B.Fail as ex:
            continue
        key = (len(fam['slide']) % 2, len(fam['fold']) % 2, len(fam['five']) % 2, len(fam['six']) % 2, len(fam['one']))
        par[key] += 1
        nq[len(fam['quad'])] += 1
        if hi - lo < 40:
            print(n, n % 8, {k: len(v) for k, v in fam.items()}, 'quads:', [(q, quad_orders(q)[:3]) for q in fam['quad']])
    print("parities (slide, fold, five, six, one):")
    for k, v in sorted(par.items()):
        print("  ", k, v)
    print("number of non-coin quads:", sorted(nq.items()))
