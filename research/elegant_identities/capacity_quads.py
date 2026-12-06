import math,sys
def smooth(S,N):
    xs=[1]
    for p in S:
        ys=[]
        for x in xs:
            y=x
            while y<=N: ys.append(y); y*=p
        xs=ys
    return sorted(xs)
def run(S,N,g):
    sm=smooth(S,N)
    import bisect
    tot=0; pot=0
    for k in range(2,N+1):
        if any(k%p==0 for p in S): continue
        c=bisect.bisect_right(sm,N//k)
        if c>=3: pot+=c
        tot+= g(c)
    tot+=len(sm)  # class 1 free
    return tot/N, pot/N
for S in [(2,),(2,3),(2,3,5)]:
    for N in [10**5]:
        q=run(S,N,lambda c:4*(c//4))
        q34=run(S,N,lambda c: c if c>=3 and c!=5 else (4 if c==5 else 0))
        print(S,N,"quad-only",q,"3/4 groups",q34[0])
