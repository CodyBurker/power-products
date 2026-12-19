import json, itertools, sys
from ortools.sat.python import cp_model
from sympy import factorint
import numpy as np
from collections import defaultdict, Counter
n=8; N=16
sols=[json.loads(l) for l in open('data_sols_n8.jsonl')]
if __name__=="__main__": Bsets=sorted(set(tuple(sorted(a for a,b,s in x)) for x in sols))[:6]
primes=[2,3,5]
def vec(x):
    f=factorint(x); return [f.get(p,0) for p in primes]
def cpcount(B):
    E=[x for x in range(1,N+1) if x not in B]
    m=cp_model.CpModel()
    X={(a,e,s):m.NewBoolVar('') for a in B for e in E for s in ((1,) if a==1 else (1,-1))}
    for a in B: m.Add(sum(v for k,v in X.items() if k[0]==a)==1)
    for e in E: m.Add(sum(v for k,v in X.items() if k[1]==e)==1)
    for i,p in enumerate(primes):
        m.Add(sum(s*e*vec(a)[i]*v for (a,e,s),v in X.items())==0)
    cnt=[0]
    class CB(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(s): cnt[0]+=1
    sv=cp_model.CpSolver(); sv.parameters.enumerate_all_solutions=True; sv.parameters.num_workers=1
    sv.parameters.max_time_in_seconds=100
    st=sv.Solve(m,CB()); return cnt[0], sv.StatusName(st)
def mitm(B):
    E=[x for x in range(1,N+1) if x not in B]
    h=n//2; B1,B2=B[:h],B[h:]
    def side(Bp):
        res=defaultdict(Counter); k=len(Bp)
        S=np.array(list(itertools.product((1,-1),repeat=k)))
        if 1 in Bp: S=S[S[:,Bp.index(1)]==1]
        M=np.array([vec(b) for b in Bp])
        for sel in itertools.permutations(E,k):
            sums=(S*np.array(sel))@M
            for row in map(tuple,sums): res[frozenset(sel)][row]+=1
        return res
    L=side(B1); R=side(B2); Es=frozenset(E); t=0
    for key,cL in L.items():
        cR=R.get(Es-key)
        if cR:
            for v,a in cL.items(): t+=a*cR.get(tuple(-x for x in v),0)
    return t
if __name__=="__main__":
 for B in Bsets:
  print(B, cpcount(list(B)), mitm(list(B)))
