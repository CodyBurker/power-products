"""Agent R: independent check of Agent B's Theorem E (exact packing of columns by 3,4,5).
Own brute force: per column enumerate all (a,b,c) with 3a+4b+5c=L; set-sum over columns of (p,r,q).
Theorem E evaluated by direct enumeration of charge vectors z (no DP shared with B)."""
import itertools, random, sys

def col_fill(L):
    out=set()
    for a in range(L//3+1):
        for c in range((L-3*a)//5+1):
            rest=L-3*a-5*c
            if rest%4==0: out.add((a,rest//4,c))
    return out

def brute(Ls):
    S={(0,0,0)}
    for L in Ls:
        F=col_fill(L)
        S={(p+a,r+b,q+c) for (p,r,q) in S for (a,b,c) in F}
    return S

def zs(L):
    return [z for z in range(-L,L+1) if (z-L)%4==0 and -3*z<=L and 5*z<=L]

def thmE(Ls,p,r,q):
    for zv in itertools.product(*[zs(L) for L in Ls]):
        if sum(zv)!=q-p: continue
        if sum(abs(z) for z in zv)>p+q: continue
        if sum(1 for L,z in zip(Ls,zv) if (L-5*z)%8)>r: continue
        return True
    return False

def check(Ls):
    S=brute(Ls); T=sum(Ls); bad=[]
    for p in range(T//3+1):
        for q in range((T-3*p)//5+1):
            rest=T-3*p-5*q
            if rest%4: continue
            r=rest//4
            if ((p,r,q) in S)!=thmE(Ls,p,r,q): bad.append((p,r,q))
    return bad

if __name__=="__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    n=0;nb=0
    # all multisets of heights 3..13, up to 3 columns; plus random 4-5 columns heights 3..20
    cases=[]
    for k in (1,2,3):
        cases+=list(itertools.combinations_with_replacement(range(3,14),k))
    for _ in range(150):
        cases.append(tuple(sorted(random.randint(3,20) for _ in range(random.randint(4,5)))))
    for Ls in cases:
        b=check(Ls); n+=1
        if b: nb+=1; print("MISMATCH",Ls,b[:5])
    print("cases",n,"mismatches",nb)
