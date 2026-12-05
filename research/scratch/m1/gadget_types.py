"""Gadget types of the hybrid tiling and their asymptotic gadget densities (design M1)."""
import re, itertools
from fractions import Fraction
src = open('PowerProducts/Tiling.lean').read()
blk = src[src.index('def fixedTiles'):]
blk = blk[:blk.index(']\n')+2]
tiles = [tuple(tuple(map(int, c.split(','))) for c in re.findall(r'\(([\d, ]+)\)', t))
         for t in re.findall(r'⟨([^⟩]*)⟩', blk)]
assert len(tiles) == 49
val = lambda v: 2**v[0]*3**v[1]*5**v[2]*7**v[3]
sub = lambda a, b: tuple(x-y for x, y in zip(a, b))
B = {'e1': (1,0,0,0), 'e2': (0,1,0,0), 'd5': (-2,0,1,0), 'd7': (0,2,0,-1)}
def name(d):
    for k, b in B.items():
        if d == b: return k
        if d == tuple(-x for x in b): return '-'+k
    return None
dens = {}
for t in tiles:
    u, v = sub(t[1], t[0]), sub(t[2], t[0])
    key = (name(u) or str(u), name(v) or str(v))
    ab = name(u) is not None and name(v) is not None
    w = sum((a+b) % 2 for a, b in zip(u, v))
    dens.setdefault(key, [0, ab, w % 2])[0] += Fraction(1, val(t[3]))
# T0 tiles beyond the fixed ones: base s = 4^a 9^b 5^c 7^d with s > 1000, type (e1, e2)
t0 = Fraction(0)
for a, b, c, d in itertools.product(range(25), range(16), range(20), range(16)):
    s = 4**a * 9**b * 5**c * 7**d
    if 1000 < s < 10**14: t0 += Fraction(1, 6*s)
print('T0 beyond fixed (truncated at 1e14): %.6f' % float(t0))
tot = 0
for k, (d, ab, odd) in sorted(dens.items(), key=lambda x: -x[1][0]):
    tot += d
    print('%-28s dens %.6f  AB=%s  parity-weight-odd=%s  (x 8/35 = %.5f A gadgets)' % (k, float(d), ab, odd, float(d)*8/35))
print('total fixed', float(tot), ' + T0', float(tot + t0), ' 64/35*total', float((tot+t0)*64/35))
