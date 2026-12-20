"""Agent R: alignment of D2's eighth-site block with the quad grid of the children.
Children of a run of consecutive odd numbers [a,b] (a odd) are [2a-1, 2b+1]; 2a-1 = 1 (mod 4) ALWAYS.
So the side left of the new block has even length iff the block's first element is = 1 (mod 4).
(1) report, for each site row of rows_out.txt, the block start mod 4 across its class;
(2) for misaligned N', search (own CP-SAT) a tiling with the block shifted by one chain element (+-2),
    same end lengths g, same number of free elements, and report its odd-tile counts."""
import itertools, re, ast, sys
from ortools.sat.python import cp_model
from rows_check import val, ends, inE
rows=[]
for l in open('rows_out_D.txt'):
    m=re.match(r"pc=(\d) t=(\d) cc=(\d) r=(\([^)]*\)) N'mod(\d+)=(\d+) g=(\([^)]*\)) sites=(\([^)]*\)).*free=(\[[^\]]*\]) tiles=(.*)$",l)
    rows.append(dict(pc=int(m[1]),t=int(m[2]),cc=int(m[3]),r=m[4],mod=int(m[5]),cl=int(m[6]),g=ast.literal_eval(m[7]),sites=ast.literal_eval(m[8]),free=ast.literal_eval(m[9]),tiles=ast.literal_eval(m[10])))
names=['Olo','Ohi','Clo','Chi']
def solve(pool,nfree,one):
    pool=sorted(pool); S=set(pool)
    cands=[]
    for k in (3,4,5):
        for sub in itertools.combinations(pool,k):
            for signs in itertools.product((1,-1),repeat=k-1):
                sg=(1,)+signs
                if sum(s*v for s,v in zip(sg,sub))==0 and 0<sum(1 for s in sg if s==1)<k: cands.append((sub,sg))
    m=cp_model.CpModel(); X=[m.NewBoolVar('') for _ in cands]; F={x:m.NewBoolVar('') for x in pool}
    occ={x:[] for x in pool}
    for v,(sub,_) in zip(X,cands):
        for x in sub: occ[x].append(v)
    for x in pool:
        if x==1 and one: m.AddExactlyOne(occ[x]+[F[x]])  # 1 tiled or loose
        else: m.AddExactlyOne(occ[x]+[F[x]])
    m.Add(sum(F[x] for x in pool if x!=1)==nfree)
    m.Minimize(sum(v*(len(c[0])!=4) for v,c in zip(X,cands)))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=60; s.parameters.num_workers=1
    st=s.Solve(m)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return None
    T=[c for v,c in zip(X,cands) if s.Value(v)]
    return T,[x for x in pool if s.Value(F[x])]
for row in rows:
    if not row['sites'][0]: continue
    starts={}
    for N in range(2**20, 2**20+4096):
        if N%row['mod']!=row['cl']: continue
        els=[val(s,N) for t in row['tiles'] for s in [u[1:] for u in t]]+[val(s,N) for s in row['free']]
        ed=ends(N,20); endset=set(x for e,ge in zip(names,row['g']) for x in ed[e][:ge])
        blk=sorted(x for x in els if x!=1 and x not in endset)
        starts.setdefault(blk[0]%4,N)
    print("row %d->%d r=%s: block start mod 4 takes values %s"%(row['pc'],row['cc'],row['r'],sorted(starts)))
    if 3 in starts:
        N=starts[3]; ed=ends(N,20)
        els=[val(s,N) for t in row['tiles'] for s in [u[1:] for u in t]]+[val(s,N) for s in row['free']]
        endset=set(x for e,ge in zip(names,row['g']) for x in ed[e][:ge])
        blk=sorted(x for x in els if x!=1 and x not in endset)
        nfree={0:1,1:2,2:0,3:1}[row['cc']]
        for sh in (-2,2):
            nb=[x+sh for x in blk]
            pool=sorted(endset|set(nb)|({1} if row['cc']==2 else set()))
            res=solve(pool,nfree,row['cc']==2)
            if res is None: print("   N'=%d shift %+d: NO TILING"%(N,sh)); continue
            T,fr=res
            print("   N'=%d shift %+d: tiling with sizes %s, free %s"%(N,sh,sorted(len(t[0]) for t in T),fr))

# (3) affine re-check of the shifted rows on the misaligned subclass (N' mod 32), at many sizes
def sym(N,x):
    if x==1: return (0,1,1)
    best=None
    for a,b in ((1,4),(1,2),(1,1),(5,8)):
        dd=x-a*N//b
        if best is None or abs(dd)<abs(best[2]): best=(a,b,dd)
    return best
def ev(s,N): return 1 if s==(0,1,1) else s[0]*N//s[1]+s[2]
if __name__=="__main__" and "--affine" in sys.argv:
    for row in rows:
        if not row['sites'][0]: continue
        N=None
        for M in range(2**20,2**20+4096):
            if M%row['mod']!=row['cl']: continue
            els=[val(s,M) for t in row['tiles'] for s in [u[1:] for u in t]]+[val(s,M) for s in row['free']]
            ed=ends(M,20); endset=set(x for e,ge in zip(names,row['g']) for x in ed[e][:ge])
            blk=sorted(x for x in els if x!=1 and x not in endset)
            if blk[0]%4==3: N=M; break
        nfree={0:1,1:2,2:0,3:1}[row['cc']]
        for sh in (-2,2):
            nb=[x+sh for x in blk]
            res=solve(sorted(endset|set(nb)|({1} if row['cc']==2 else set())),nfree,row['cc']==2)
            if res is None: continue
            T,fr=res
            ST=[[(s,sym(N,x)) for s,x in zip(t[1],t[0])] for t in T]; SF=[sym(N,x) for x in fr]
            ok=0; bad=[]
            for mag in range(12,41,2):
                M=(1<<mag)+ (N-(1<<mag))%32
                tiles=[[(s,ev(x,M)) for s,x in t] for t in ST]; fr2=[ev(x,M) for x in SF]
                ed=ends(M,20); es=set(x for e,ge in zip(names,row['g']) for x in ed[e][:ge])
                allel=[x for t in tiles for _,x in t]+fr2
                b2=sorted(x for x in allel if x!=1 and x not in es)
                good=(all(sum(s*x for s,x in t)==0 for t in tiles) and len(allel)==len(set(allel))
                      and all(x==1 or inE(x,M) for x in allel) and es<=set(allel)
                      and len(b2)==4 and b2==list(range(b2[0],b2[0]+8,2)) and b2[0]%4==1)
                ok+=good
                if not good: bad.append(M)
            print("row %d->%d r=%s shift %+d: tiles %s free %s : affine check %d/15 sizes OK %s"%(row['pc'],row['cc'],row['r'],sh,
                  [[('+' if s>0 else '-')+'%s'%(x,) for s,x in t] for t in ST],SF,ok,bad[:2]))
            break
