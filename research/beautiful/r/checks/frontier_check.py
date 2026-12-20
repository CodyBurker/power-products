"""Agent R: own check of D's end table (RULES_T §0): for each end, children of the k extreme elements of E(N)
(x odd -> 2x+-1, x=2 mod 4 -> 2x+-2), restricted to E(N'), plus elements of E(N') outside the image of E(N),
equal the 2k+c extreme elements of the same end at N'; elsewhere the split is a bijection."""
from rows_check import ends, inE
import sys
TAB={0:[(0,0,0,0),(0,1,0,1)],2:[(-1,0,-1,-1),(-1,1,-1,0)],4:[(1,0,1,0),(1,1,1,1)],6:[(0,0,0,-1),(0,1,0,0)]}
names=['Olo','Ohi','Clo','Chi']
def E(N): return [x for x in range(1,N+1) if inE(x,N)]
def ch(x): d=1 if x%2 else 2; return (2*x-d,2*x+d)
bad=0
for N in range(64,int(sys.argv[1]),2):
    e=E(N)
    for T in (0,1):
        Np=2*N+2*T; ep=set(E(Np)); img=set(c for x in e for c in ch(x))
        extra=ep-img; lost=img-ep
        k=6; en=ends(N,k); enp=ends(Np,2*k+2)
        for i,nm in enumerate(names):
            c=TAB[N%8][T][i]
            kids=set(y for x in en[nm] for y in ch(x) if y in ep)|(extra&set(enp[nm]))
            if kids!=set(enp[nm][:2*k+c]): bad+=1; print("END MISMATCH",N,T,nm)
        # all extra/lost elements must be within the end windows
        win=set(y for nm in names for y in enp[nm][:2*k+2])|set(y for nm in names for x in en[nm] for y in ch(x))
        if not (extra|lost)<=win: bad+=1; print("NON-END DISCREPANCY",N,T,sorted((extra|lost)-win)[:5])
print("mismatches",bad)
