import re
from collections import Counter
src=open('CoinsRule.lean').read()
def lit(ns,name):
    blk=src.split(f'namespace {ns}\n')[1]
    m=re.search(rf'def {name} : List \(ℕ × ℕ\) := (\[.*?\])\n',blk)
    return eval(m.group(1))
def fac(x):
    c=Counter();p=2
    while p*p<=x:
        while x%p==0: c[p]+=1;x//=p
        p+=1
    if x>1:c[x]+=1
    return c
sols={'N3':([(4,3)],[(2,6),(1,5)])}
for n in [11,14,22,37,48]:
    sols[f'N{n}']=(lit(f'N{n}','lhsD'),lit(f'N{n}','rhsD'))
for k,(L,R) in sols.items():
    n=int(k[1:])
    flat=[x for p in L+R for x in p]
    ok=sorted(flat)==list(range(1,2*n+1))
    def pe(S):
        c=Counter()
        for a,b in S:
            for p,e in fac(a).items(): c[p]+=e*b
        return c
    pl,pr=pe(L),pe(R)
    pl={p:e for p,e in pl.items() if e};pr={p:e for p,e in pr.items() if e}
    PL=1
    for a,b in L: PL*=a**b
    PR=1
    for a,b in R: PR*=a**b
    print(k,'perm',ok,'eq',PL==PR,'npow',len(L),len(R),len(L)+len(R),'digits',len(str(PL)),len(str(PR)),'primes',dict(sorted(pl.items())), pl==pr)
# torque per column for n=11
def col_torques(n,L,R):
    cols={}
    for side,S in ((1,L),(-1,R)):
        for a,b in S:
            k=a;j=0
            while k%2==0:k//=2;j+=1
            cols.setdefault(k,[]).append((j,side,b))
    out={}
    for k,v in sorted(cols.items()):
        out[k]=(sorted(v), sum(j*s*b for j,s,b in v), sum(s*b for j,s,b in v))
    return out
for n in [11,14,22,37,48]:
    L,R=sols[f'N{n}']
    print('n',n)
    for k,v in col_torques(n,L,R).items(): print('  col',k,v)
