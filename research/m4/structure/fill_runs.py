"""Fill below A: provable disjoint 5-runs of E-cells (class-run rule x = s*k, k rough, A/t4(s) < k <= A/s,
for all A in [a, b]) per grid interval. Usage: fill_runs.py lo hi frac [s,s,...]. Untrusted discovery aid."""
import sys
sys.path[:0] = ['/home/user/power-products/.claude/worktrees/agent-a0e5b2cbcc2f604ef/research/scratch/m3/proof']
from layout_exact import tileOf
from facts import val
from math import gcd
def sv(x):
    v=[0,0,0,0]
    for i,p in enumerate((2,3,5,7)):
        while x%p==0: x//=p; v[i]+=1
    return tuple(v), x
SALLOW=None
def guaranteed(x, a, b):
    v,k = sv(x)
    s = x//k
    if SALLOW is not None and s not in SALLOW: return False
    t4 = val(tileOf(v)[3])
    return s*k <= a and b < t4*k
def runs(a,b,L=5):
    c=0;x=a//6+1
    while x+L-1<=a:
        if all(guaranteed(x+i,a,b) for i in range(L)): c+=1;x+=L
        else: x+=1
    return c
lo, hi, frac = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
if len(sys.argv)>4: SALLOW=set(map(int,sys.argv[4].split(",")))
a=lo; worst=None; cnt=0
while a<=hi:
    b=min(hi,int(a*(1+frac)))
    r=runs(a,b); cnt+=1
    if worst is None or r<worst[0]: worst=(r,a,b)
    a=b+1
print('intervals',cnt,'worst',worst, flush=True)
