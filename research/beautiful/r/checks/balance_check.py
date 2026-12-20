"""Agent R: checks of Agent C's BALANCE.md.
(1) |D| < 3N/4 with C's explicit orders: exhaustive triples and 2v2/3v1 quads at N=64,96; random fives; plus
    the best order over all permutations (min |D|) for comparison.
(2) ladder reach: one quad per scale 2..2^J (+spare), two per scale, two per scale+... exact reachable sets.
(3) tiles containing the number 1 (class n = 2 mod 8): best |D| for the unit five of D2 and G's {1,v|v+1}."""
import itertools, random
def E(N): return [x for x in range(1,N+1) if (x%2==1 and 4*x>N) or (x%4==2 and 2*x>N)]
def D(order):  # order: list of (sign,value)
    return sum(i*s*v for i,(s,v) in enumerate(order))
def best(tile):
    return min(abs(D(list(p))) for p in itertools.permutations(tile))
def c_order(P,Q):
    """C's order; P = side with more elements or (2v2) side containing the max."""
    P=sorted(P);Q=sorted(Q)
    if len(P)==2 and len(Q)==1:  # {a,b|a+b}: order (a,c,b)
        a,b=P; return [(1,a),(-1,Q[0]),(1,b)]
    if len(P)==2 and len(Q)==2:
        if max(Q)>max(P): P,Q=Q,P
        b,a=P; e,c=Q
        return [(-1,e),(1,b),(1,a),(-1,c)]
    if len(P)==3 and len(Q)==1:
        x0,x1,x3=P; return [(1,x0),(1,x1),(-1,Q[0]),(1,x3)]
    if len(P)==3 and len(Q)==2:
        p1,p2,p3=P; qs,qb=Q
        i,k,m=(p1,p3,p2) if p2-p1<=p3-p2 else (p2,p1,p3)
        return [(1,i),(-1,qs),(1,k),(-1,qb),(1,m)]
    raise ValueError
worst={}
def rec(kind,N,P,Q):
    o=c_order(P,Q); assert sum(s*v for s,v in o)==0
    r=abs(D(o))/N; worst[kind]=max(worst.get(kind,0),r)
    if 4*abs(D(o))>=3*N: print("BOUND FAILS",kind,N,P,Q,D(o))
def main():
    for N in (64,96,130):
        e=E(N); S=set(e)
        for a,b in itertools.combinations(e,2):
            if a+b in S: rec('3',N,[a,b],[a+b])
        for a,b,c in itertools.combinations(e,3):
            if a+b+c in S: rec('4:3v1',N,[a,b,c],[a+b+c])
        for (a,b),(c,d) in itertools.combinations(itertools.combinations(e,2),2):
            if a+b==c+d and len({a,b,c,d})==4: rec('4:2v2',N,[a,b],[c,d])
        random.seed(N)
        for _ in range(20000):
            P=random.sample(e,3); t=sum(P)
            Q=[x for x in e if t-x in S and t-x!=x and x not in P and t-x not in P]
            if Q: q=random.choice(Q); rec('5:3v2',N,P,[q,t-q])
    print("worst |D|/N with C's orders:",worst)
    # (3) tiles with the element 1
    for N in (1028,4100):
        x=5*N//8-1 if (5*N//8)%2==0 else 5*N//8
        t=[(1,1),(1,x),(1,N-1),(-1,x+2),(-1,N-2)]; assert sum(s*v for s,v in t)==0
        print("unit five N=%d best|D|/N=%.3f"%(N,best(t)/N))
        v=N-2 if (N-2)%4==2 else N-4
        print("G-type {1,v|v+1} v=%d best|D|/N=%.3f"%(v,best([(1,1),(1,v),(-1,v+1)])/N))
    # (2) ladder reach
    def reach(steps):
        R={0}
        for d in steps:
            R={r+s*d*k for r in R for k in (0,3,4,5) for s in (1,-1)}
        return R
    def maxcont(R):
        m=0
        while m+2 in R and -(m+2) in R: m+=2
        return m
    for J in range(2,8):
        one=[2**j for j in range(1,J+1)]
        print("J=%d one/scale %d (claim %d); +spare %d (claim %d); two/scale %d (claim %d); one/scale + 2 extra at top %d"%(
            J,maxcont(reach(one)),10*(2**J-1),maxcont(reach(one+[2])),10*2**J,maxcont(reach(one+one)),20*(2**J-1),maxcont(reach(one+[2**J,2**J]))))

if __name__=="__main__": main()
