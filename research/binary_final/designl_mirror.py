import sys
from math import isqrt
def odd(x):
    while x%2==0: x//=2
    return x
def run(n):
    N=2*n
    colKeys=[k for k in range(n//2+1) if k%2==1 and k>=3 and 4*k<=N]
    colLen=lambda k: (N//k).bit_length()
    sig=N//4+1+(N//4)%2; tau=n-1+n%2
    s=isqrt(87*N//128); p=s if s%2 else s-1
    eps=1 if n%4==1 else 0
    leff={k:colLen(k)-(1 if n%4==1 and k==p else 0) for k in colKeys}
    m=sum(1 for L in leff.values() if L%2==1); F=sum(1 for L in leff.values() if L%4==1); H=sum(1 for L in leff.values() if L%4==2)
    c=N//32; a=m-c; x0=2*sig+4*a+4*eps; xi=tau+2*c+2; x1=x0+8*H
    hole=3*sig+4*a-2*F-2; e=sig+2*a
    G=[]  # list of (name, [(x,side)])  side True=left
    loose=lambda A,B,d:[(A+d,True),(A,False),(B+d,False),(B,True)]
    for i in range(F):
        x=xi+4*i; s_=sig+2*i; v=2*sig+4*(a-1-i)
        G.append(('five',[(x+2,False),(x,True),(s_,False),(s_+v+2,True),(v,False)]))
    for j in range(H):
        y=x0-1+8*j
        G.append(('six',[(y+2,False),(y,True),(y+4,True),(y+6,False),(y+1,False),(y+5,True)]))
    for j in range(c):
        b=tau+2+2*j; v=2*tau-4*(c-1-j); s_=v-b
        G.append(('ctr',[(s_,False),(v,True),(b,False)]))
    for t in range(a-F):
        i=F+t; s_=sig+2*i; v=2*sig+4*(a-1-i)
        G.append(('tri',[(s_,False),(s_+v,True),(v,False)]))
    coins=[loose(x1,x1+3,1),loose(x1+9,x1+15,2),loose(x1-1,x1+7,6)]
    runs=[(sig+2*a+2*eps,tau-4*c,2),(tau-2*c+2,tau,2),(3*sig+4*a,N-1,2),(x1+8,2*tau-4*c,4),(x1+19,3*sig+2*a-4,2)]
    runs+= [(xi+4*F,p*p-2,2),(p*p+2,x0-3,2)] if n%4==1 else [(xi+4*F,x0-3,2)]
    quads=[];junk=([1] if n%4==2 else [])+[hole];sp={2:[],4:[]}
    for lo,hi,d in runs:
        cnt=max(hi-lo,0)//d+1
        for t in range(cnt//4):
            x=lo+4*d*t; quads.append([(x,False),(x+d,True),(x+2*d,True),(x+3*d,False)])
        r=lo+4*d*(cnt//4)
        if cnt%4>=2: sp[d].append(r)
        if cnt%4==1: junk.append(r)
        if cnt%4==3: junk.append(r+2*d)
    lo_=[]; 
    for d in (2,4):
        D=sp[d]
        while len(D)>=2:
            A,B=D.pop(0),D.pop(0); lo_.append(loose(A,B,d))
        if D: junk+= [D[0],D[0]+d]
    allq=coins+lo_+quads
    dem=lambda L: [5]+[4]*((L-5)//4) if L%4==1 else [6]+[4]*((L-6)//4) if L%4==2 else [3]+[4]*((L-3)//4) if L%4==3 else [4]*(L//4)
    qNeed=sum(dem(L).count(4) for L in leff.values())
    groups=[g for _,g in G]+allq[:qNeed]
    junk1=sorted(junk)+[x for g in allq[qNeed:] for x,_ in g]
    isBase=lambda x: (4*odd(x)<=N and not(n%4==2 and x==1)) or (n%4==1 and x==p*p)
    exps=sorted(x for x in range(1,N+1) if not isBase(x))
    used=sorted([x for g in groups for x,_ in g]+junk1+([e,2*e] if n%4==1 else []))
    zero=all(sum(x for x,s in g if s)==sum(x for x,s in g if not s) for g in groups)
    start1=1 if n%4==2 else 0
    L1=colLen(1)
    print(n, 'cover',used==exps,'zero',zero,'len1',start1+len(junk1)==L1,'junk',len(junk),'leftq',len(allq)-qNeed, 'ghost', 4*p*p>N and p*p<=N if n%4==1 else '-')
    if used!=exps:
        from collections import Counter
        cu,ce=Counter(used),Counter(exps)
        print(' extra',sorted((cu-ce).elements())[:10],' missing',sorted((ce-cu).elements())[:10])
for n in map(int,sys.argv[1:]): run(n)
