# max number of cells of the 3-smooth set Sigma(c) covered by disjoint multiplicative parallelograms
import itertools, functools, math, sys
def smooth(c):
    xs=[]; a=1
    while a<=c:
        b=a
        while b<=c: xs.append(b); b*=3
        a*=2
    return sorted(xs)
def maxcover(pts):
    # pts: list of (i,j); parallelogram: 4 distinct with p1+p4=p2+p3
    pts=sorted(pts); idx={p:t for t,p in enumerate(pts)}
    quads=set()
    for a,b,c in itertools.combinations(range(len(pts)),3):
        P=[pts[a],pts[b],pts[c]]
        for x,y,z in [(0,1,2),(1,0,2),(2,0,1)]:
            # p_x + d = p_y + p_z  -> d = p_y+p_z-p_x
            d=(P[y][0]+P[z][0]-P[x][0],P[y][1]+P[z][1]-P[x][1])
            if d in idx and idx[d] not in (a,b,c):
                quads.add(frozenset((a,b,c,idx[d])))
    quads=[sorted(q) for q in quads]
    n=len(pts); best=[0]
    by=[[] for _ in range(n)]
    for q in quads: by[q[0]].append(q)
    @functools.lru_cache(None)
    def rec(mask):
        # first uncovered
        i=0
        while i<n and mask>>i&1: i+=1
        if i==n: return 0
        r=rec(mask|1<<i)  # leave i uncovered
        for q in quads:
            if q[0]<i: continue
            if i not in q: continue
            if any(mask>>t&1 for t in q): continue
            m2=mask
            for t in q: m2|=1<<t
            r=max(r,4+rec(m2))
        return r
    return rec(0)
res=[]
prev=None
for c in smooth(3000):
    s=smooth(c)
    pts=[]
    for v in s:
        i=0
        while v%2==0: v//=2; i+=1
        j=0
        while v%3==0: v//=3; j+=1
        pts.append((i,j))
    if len(pts)>22: break
    m=maxcover(pts)
    print(c,len(pts),m,flush=True)
