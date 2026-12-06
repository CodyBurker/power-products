from fractions import Fraction as F
def smooth(c):
    xs=[]; a=1
    while a<=c:
        b=a
        while b<=c: xs.append(b); b*=3
        a*=2
    return sorted(xs)
S=smooth(10**12)
def P(psi): return 0 if psi<5 else 4*((psi-1)//4)
def Q(psi): return 4*(psi//4)
for name,f in [("para",P),("anyquad",Q)]:
    tot=0.0
    for t in range(len(S)):
        lo=S[t]; hi=S[t+1] if t+1<len(S) else float('inf')
        # c in [lo,hi): Psi = t+1; integral of 1/c^2 = 1/lo-1/hi
        tot+= f(t+1)*(1/lo-(0 if hi==float('inf') else 1/hi))
    print(name, tot/3)
