from delta import cols
import collections
S=collections.defaultdict(set)
for N in range(16,20002,2):
    P=cols(N); v=1 if N%8==2 else 0
    for Np in (2*N,2*N+2):
        C=cols(Np); vp=1 if Np%8==2 else 0
        S[(N%8,Np%8)].add(sum(C.values())+vp-2*(sum(P.values())+v))
print(dict(S))
