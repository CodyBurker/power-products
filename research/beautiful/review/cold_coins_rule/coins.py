import itertools
# coin x,x+d,x+2d,x+3d: signs + - - + ; find level orders with x-independent torque
for d in (2,4):
    s=[1,-1,-1,1]
    res={}
    for L in itertools.permutations(range(4)):
        if sum(s[k]*L[k] for k in range(4))!=0: continue
        tq=d*sum(s[k]*L[k]*k for k in range(4))
        res.setdefault(tq,L)
    print(d,sorted(res.items()))
