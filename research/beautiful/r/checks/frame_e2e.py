"""Agent R: end-to-end test of the frame lemma (SYNTHESIS_1 §1/§4/§8) on Agent X's tilings (layer T only).
Layers C and L are done here independently: (C) CP-SAT on per-column counts (a,b,c) (Theorem E would do),
(L) Agent C's recipe: C's small orders, greedy mirroring, a parity-switch triple, exhaustive ladder.
Then the pairs are built and the ORIGINAL statement is checked with exact big integers.
Usage: frame_e2e.py file.json.gz [...]   (input files are untrusted data; this script only parses JSON)"""
import gzip, json, sys, itertools
from ortools.sat.python import cp_model
from balance_check import c_order, D
def inE(x,N): return (x%2==1 and 4*x>N) or (x%4==2 and 2*x>N)
def run(path):
    d=json.load(gzip.open(path)); N=d['N']; n=N//2; z=d['z']
    tiles=[[(s,v) for v,s in t] for t in d['tiles']]
    lad=[]; 
    for step,ts in d['ladder'].items():
        for t in ts: lad.append((int(step),sorted([(s,v) for v,s in t],key=lambda x:x[1])))
    ladset=[sorted(v for _,v in t) for _,t in lad]
    # (T) partition check
    els=[v for t in tiles for _,v in t]
    assert all(sum(s*v for s,v in t)==0 for t in tiles), "nonzero tile"
    want=set(x for x in range(1,N+1) if inE(x,N))
    if n%4 in (0,3): want-= {z}; freecell=True
    elif n%8==2: want|={1}; freecell=False
    else: raise SystemExit("class not handled here")
    assert len(els)==len(set(els)) and set(els)==want, "not a partition of E-minus-free"
    # columns
    t=N.bit_length()-1
    cols={1:[2**i for i in range(1,t+1)]}
    for k in range(3,N//4+1,2):
        cols[k]=[k*2**i for i in range(0,64) if k*2**i<=N]
    sizes=[len(x) for x in tiles]
    assert sum(sizes)==sum(len(c) for c in cols.values()), "board size"
    # (C) packing by counts
    m=cp_model.CpModel(); K=list(cols); X={}
    for k in K:
        L=len(cols[k]); X[k]=[m.NewIntVar(0,L//s,'') for s in (3,4,5)]
        m.Add(3*X[k][0]+4*X[k][1]+5*X[k][2]==L)
    for i,s in enumerate((3,4,5)):
        m.Add(sum(X[k][i] for k in K)==sizes.count(s))
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=60; S.parameters.num_workers=1
    assert S.Solve(m) in (cp_model.OPTIMAL,cp_model.FEASIBLE), "packing infeasible"
    # (L) orders
    ladder_ids=set()
    for _,lt in lad:
        for j,tt in enumerate(tiles):
            if sorted(v for _,v in tt)==sorted(v for _,v in lt): ladder_ids.add(j)
    order={}
    for j,tt in enumerate(tiles):
        if j in ladder_ids: continue
        P=[v for s,v in tt if s==1]; Q=[v for s,v in tt if s==-1]
        if len(P)<len(Q) or (len(P)==len(Q) and max(Q)>max(P)): P,Q=Q,P; flip=-1
        else: flip=1
        o=c_order(P,Q); order[j]=[(flip*s,v) for s,v in o]
    # greedy mirroring, largest first
    Ssum=0
    for j in sorted(order,key=lambda j:-abs(D(order[j]))):
        if D(order[j])*Ssum>0 or (Ssum==0 and False): order[j]=order[j][::-1]
        Ssum+=D(order[j])
    if Ssum%2:
        # parity switch: some triple to an order of the other parity, choose the one minimizing |S|
        best=None
        for j in order:
            if len(order[j])!=3: continue
            for p in itertools.permutations(order[j]):
                dd=D(list(p))
                if (dd-D(order[j]))%2:
                    cand=abs(Ssum-D(order[j])+dd)
                    if best is None or cand<best[0]: best=(cand,j,list(p))
        _,j,p=best; Ssum+=D(p)-D(order[j]); order[j]=p
    # ladder: exhaustive over rung orders
    rung_opts=[]
    for j in ladder_ids:
        opts={}
        for p in itertools.permutations(tiles[j]):
            opts.setdefault(D(list(p)),list(p))
        rung_opts.append((j,opts))
    reach={0:{}}
    for j,opts in rung_opts:
        new={}
        for r,ch in reach.items():
            for dv,p in opts.items():
                if r+dv not in new: new[r+dv]={**ch, j:p}
        reach=new
    assert -Ssum in reach, "ladder cannot close residue %d"%Ssum
    for j,p in reach[-Ssum].items(): order[j]=p
    assert sum(D(order[j]) for j in order)==0
    # placement: stack tiles in columns per counts
    pool={3:[],4:[],5:[]}
    for j in order: pool[len(order[j])].append(j)
    pairs=[]
    if freecell: pairs.append((1,z,1))
    for k in K:
        cells=cols[k]; pos=0
        for i,s in enumerate((3,4,5)):
            for _ in range(S.Value(X[k][i])):
                j=pool[s].pop()
                for (sg,v) in order[j]:
                    pairs.append((cells[pos],v,sg)); pos+=1
        assert pos==len(cells)
    # ORIGINAL statement
    lhs=[(a,b) for a,b,s in pairs if s==1]; rhs=[(a,b) for a,b,s in pairs if s==-1]
    flat=[x for a,b,_ in pairs for x in (a,b)]
    assert len(pairs)==n and sorted(flat)==list(range(1,N+1)), "not a permutation of 1..2n"
    L=1
    for a,b in lhs: L*=a**b
    R=1
    for a,b in rhs: R*=a**b
    print("N=%d n=%d (n mod 8 = %d): %d tiles, ladder %d rungs, residue before ladder %d, products equal: %s (%d bits)"%(N,n,n%8,len(tiles),len(ladder_ids),Ssum,L==R,L.bit_length()))
for p in sys.argv[1:]: run(p)
