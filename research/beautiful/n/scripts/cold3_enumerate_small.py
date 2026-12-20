import itertools, sys
def factor(x):
    f={}
    p=2
    while x>1:
        while x%p==0:
            f[p]=f.get(p,0)+1; x//=p
        p+=1
    return f
def oddpart(x):
    while x%2==0: x//=2
    return x
def solutions(n):
    N=2*n
    primes=[p for p in range(2,N+1) if all(p%q for q in range(2,p))]
    fac={x:factor(x) for x in range(1,N+1)}
    forced=set()
    for p in primes:
        if p>n: forced.add(p)
        elif 3*p>N: forced|={p,2*p}
    rest=[x for x in range(1,N+1) if x not in forced]
    sols=[]
    for extra in itertools.combinations(rest,n-len(forced)):
        exps=sorted(forced|set(extra))
        bases=[x for x in rest if x not in extra]
        for perm in itertools.permutations(exps):
            vecs=[tuple(fac[a].get(p,0)*b for p in primes) for a,b in zip(bases,perm)]
            nz=[i for i,v in enumerate(vecs) if any(v)]
            k=len(nz)
            # meet in the middle on signs
            for mask in range(1<<(k-1)):
                tot=[0]*len(primes)
                for idx,i in enumerate(nz):
                    s=1 if (idx==0 or not (mask>>(idx-1))&1) else -1
                    v=vecs[i]
                    for t in range(len(primes)): tot[t]+=s*v[t]
                if not any(tot):
                    L=[];R=[]
                    for idx,i in enumerate(nz):
                        s=1 if (idx==0 or not (mask>>(idx-1))&1) else -1
                        (L if s==1 else R).append((bases[i],perm[i]))
                    one=[(bases[i],perm[i]) for i in range(n) if bases[i]==1]
                    sols.append((L,R,one))
    return sols,forced
def is_column(L,R):
    col={}
    for s,side in ((1,L),(-1,R)):
        for a,b in side:
            col[oddpart(a)]=col.get(oddpart(a),0)+s*b
    return all(v==0 for m,v in col.items() if m!=1)
for n in [6,7]:
    S,forced=solutions(n)
    print(n,'forced exps',sorted(forced),'#sols',len(S),'#column-type',sum(is_column(L,R) for L,R,o in S), '#with base 1', sum(1 for L,R,o in S if o))
    for L,R,o in S[:40]:
        print('  ',L,'=',R,'free',o,'COL' if is_column(L,R) else '')
