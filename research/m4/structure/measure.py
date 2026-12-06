"""Measure M3-layout resources at small n (research/m4/structure). Untrusted discovery aid."""
import os
import sys
from collections import Counter
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../..'))
os.chdir(ROOT)
sys.path[:0] = ['research/scratch/m3', 'research/scratch/m3/proof', 'scripts', 'research/scratch',
                'research/scratch/m1']
from m3_layout import layout  # noqa: E402
import square_construct as sc  # noqa: E402
from construct_m3_v2 import as_basis  # noqa: E402


def types(bs):
    out = []
    for t, k in bs:
        u = sc.sub(sc.vec(t[1]), sc.vec(t[0]))
        v = sc.sub(sc.vec(t[2]), sc.vec(t[0]))
        out.append((u, v))
    return out


def fam(u, v):
    bu, bv = as_basis(u), as_basis(v)
    return ''.join(sorted((bu[0], bv[0]))) if bu and bv else None


if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        L = layout(n)
        E = sorted(L['E'])
        G, A, hi = L['G'], L['A'], L['hi']
        ty = types(L['bs'])
        c = Counter(ty)
        ab = Counter(fam(*t) for t in ty)
        odd = sum(1 for t, m in c.items() if m % 2)
        pairs = Counter(b - a for a, b in zip(E[0::2], E[1::2]))
        print(f"n={n} N={L['N']} A={A} hi-A={hi - A} G={G} types={len(c)} oddtypes={odd} AB={dict(ab)} "
              f"minE/A={E[0] / A:.3f} gapcounts={dict(sorted(pairs.items()))}", flush=True)
