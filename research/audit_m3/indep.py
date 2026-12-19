"""Independent re-derivation (auditor) of the M3 numeric facts. Does NOT import the author's code.
Data read directly from Lean sources: fixedTiles (Tiling.lean), core sizes (Core.lean, typed in).
Usage: indep.py <cmd> ...   (see main)"""
import re, sys, os
from math import gcd, isqrt
from fractions import Fraction
from functools import lru_cache
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))

# ---- tiles, straight from the Lean source
src = open(os.path.join(ROOT, 'PowerProducts', 'Tiling.lean')).read()
i0 = src.index('def fixedTiles : List Tile :=')
body = src[i0: src.index(']', src.index('⟩]', i0)) + 1]
vs = [tuple(int(z) for z in m) for m in re.findall(r'\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)', body)]
TILES = [tuple(vs[i:i + 4]) for i in range(0, len(vs), 4)]
assert len(TILES) == 49, len(TILES)
def val(v): return 2**v[0] * 3**v[1] * 5**v[2] * 7**v[3]
def t0base(v): return (2*(v[0]//2), 2*(v[1]//2), v[2], v[3])
def t0tile(b): return (b, (b[0]+1, b[1], b[2], b[3]), (b[0], b[1]+1, b[2], b[3]), (b[0]+1, b[1]+1, b[2], b[3]))
def tileOf(v):
    if val(t0base(v)) <= 1000:
        for t in TILES:
            if v in t: return t
    return t0tile(t0base(v))
CORE = {0: (4, 2, 0), 1: (13, 4, 10), 2: (6, 3, 0), 3: (11, 4, 6)}   # (c_r, coreT, coreJ) from Core.lean

# ---- rough numbers
RT = [0]*211
for x in range(1, 211): RT[x] = RT[x-1] + (gcd(x, 210) == 1)
def Phi(x): return 0 if x <= 0 else 48*(x//210) + RT[x % 210]
def rough(x): return gcd(x, 210) == 1

def smooth(X):
    out = []
    a = 0
    while 2**a <= X:
        b = 0
        while 2**a*3**b <= X:
            c = 0
            while 2**a*3**b*5**c <= X:
                d = 0
                while 2**a*3**b*5**c*7**d <= X:
                    out.append((a, b, c, d)); d += 1
                c += 1
            b += 1
        a += 1
    return out
SM = smooth(2*10**6)
TOPS = sorted(val(v) for v in SM if tileOf(v)[3] == v)
MTOP = {val(v): val(tileOf(v)[3]) for v in SM}
def gadgetCount(A): return sum(Phi(A//v) for v in TOPS if v <= A)
def gcount(r, A): return gadgetCount(A) - CORE[r][1]   # valid for A >= 20 (core tops <= 20)

# ---- residues
def Rg(g): return [p for p in range(210) if not any(rough(p+t) for t in range(1, g))]
def Dg(g):
    R = Rg(g); return sorted({(b-a) % 210 for a in R for b in R})
DG = {g: set(Dg(g)) for g in range(1, 11)}
def adm(g, upto):
    return [q for q in range(g+1, upto) if q % 210 in DG[g]]
def lag(g):
    d = len(DG[g]); a = adm(g, g+1+420)[:d]
    return max(210*i - d*(a[i]-g-1) for i in range(d))
@lru_cache(None)
def pref(g):
    a = adm(g, 10**6); out = [0]
    for q in a:
        out.append(out[-1] + q + g + 1)
        if out[-1] > 5*10**6: break
    return out
def Kexact(g, s):
    p = pref(g); k = 0
    while p[k+1] <= s: k += 1
    return k
def Klag(g, s):     # largest k with 105k^2 - beta k <= d s
    d = len(DG[g]); beta = 105 + lag(g) - d*(2*g+2); k = 0
    while 105*(k+1)**2 - beta*(k+1) <= d*s: k += 1
    return k
def Kwin(g, s):     # Twinless.lean as is: q_i >= g+1+210*floor((i-1)/d)
    d = len(DG[g]); k = 0; tot = 0
    while True:
        tot2 = tot + (g+1 + 210*(k//d)) + g + 1
        if tot2 > s: return k
        tot = tot2; k += 1

# ---- ladder (own implementation of Lemma 5 rule)
def ladder(NEED):
    c, S, nsq = 364, 419, 14
    while S < NEED:
        jmax = (S + 1 - c)//2
        assert jmax >= 1
        if S + jmax*(c+2*jmax) >= NEED:
            j = 1
            while S + j*(c+2*j) < NEED: j += 1
        else:
            j = jmax
        assert c + 2*j <= S + 1
        S += j*(c+2*j); c += 4*j; nsq += j
    return c, nsq

def cdiv(a, b): return -(-a//b)

# ---- L3 upper bound for hi (own): all smooth s with m_s > s, exact Phi, and the linear version
def L3_exact(A, Smax):
    # 4 gcount <= A - sum_s (Phi(A/s) - Phi(A/m_s)); hi = 8 gcount + 4t <= 2(A - sum) + 16
    tot = sum(Phi(A//s) - Phi(A//MTOP[s]) for s in MTOP if s <= Smax and MTOP[s] > s)
    return 2*(A - tot) + 16

def conds(A, hi_lo, hi_hi, K=Kexact, C_EXTRA=19):
    a6 = cdiv(A, 6); span = A + 101 - a6
    NEED = hi_hi - a6
    D, nsq = ladder(NEED)
    btw = sum(K(g, span) for g in range(1, 11)) + C_EXTRA
    sup = sum(Phi(A//v) - 2 for v in (6, 10, 18))
    return dict(A=A, span=span, NEED=NEED, D=D, nsq=nsq, btw=btw, sup=sup,
                T=sup - btw - nsq - 3, R=hi_lo - A - 100 - D)

def selA(r, G):
    lo, hi = 20, 4*G + 100
    while gcount(r, hi) < G: hi *= 2
    while lo < hi:
        m = (lo+hi)//2
        if gcount(r, m) >= G: hi = m
        else: lo = m+1
    return lo
def A_of_n(n):
    r = n % 4; c, t, j = CORE[r]; G = (n - c)//4
    return r, G, selA(r, G), 4*t + 8*G

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'table':
        for g in range(1, 11):
            d = len(DG[g]); e = lag(g)
            print(g, len(Rg(g)), d, e, 105 + e - d*(2*g+2))
    elif cmd == 'at':
        for A in map(int, sys.argv[2:]):
            gc = gadgetCount(A)
            hi_ex_hi = 8*gc - 8; hi_ex_lo = 8*gc - 16
            print('A', A, 'gadgetCount', gc, 'L3exact(all s<=A)', L3_exact(A, A), 'hi in', (hi_ex_lo, hi_ex_hi))
            print('  exact layout, Kexact:', conds(A, hi_ex_lo, hi_ex_hi))
            print('  exact-hi_lo, L3 hi_hi(linear 1.07346A+342):', conds(A, hi_ex_lo, int(Fraction(107346,100000)*A)+342))
            print('  Klag :', conds(A, hi_ex_lo, int(Fraction(107346,100000)*A)+342, K=Klag))
            print('  Kwin (Twinless.lean as is):', conds(A, hi_ex_lo, int(Fraction(107346,100000)*A)+342, K=Kwin))
    elif cmd == 'n0':
        lo, hi_ = int(sys.argv[2]), int(sys.argv[3])
        for n in range(lo, hi_+1):
            r, G, A, hi = A_of_n(n)
            print(n, r, G, A, hi)

def scan_R_exact(lo, hi):
    """(R) with the TRUE exact layout values: hi >= 8 gadgetCount(A) - 16 (all tops), hi <= 8gc - 8."""
    last = None
    for A in range(lo, hi+1):
        gc = gadgetCount(A)
        c = conds(A, 8*gc - 16, 8*gc - 8)
        if c['R'] < 0: last = A
    return last
if __name__ == '__main__' and sys.argv[1] == 'scanR':
    print('largest A failing (R) with exact layout in range:', scan_R_exact(int(sys.argv[2]), int(sys.argv[3])))

def L3lin(A): return int(Fraction(107346, 100000)*A) + 342
if __name__ == '__main__' and sys.argv[1] == 'scanT':
    K = {'exact': Kexact, 'lag': Klag}[sys.argv[2]]
    lo, hi = int(sys.argv[3]), int(sys.argv[4])
    last = None
    for A in range(lo, hi+1):
        c = conds(A, 0, L3lin(A), K=K)
        if c['T'] < 0: last = A
    print('T with', sys.argv[2], 'largest failing A in', lo, hi, ':', last)
if __name__ == '__main__' and sys.argv[1] == 'paper':
    from math import sqrt
    for A in (17000, 17195, 17200, 17300, 400000):
        print(A, 0.07175*A - 9.21*sqrt(A) - 26)
