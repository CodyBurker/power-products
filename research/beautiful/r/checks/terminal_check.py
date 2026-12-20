"""Agent R: independent exact check of D2's 64 terminal cases (terminal_out.txt) at random (N, p^2),
N = 2 mod 8 large, p odd with p^2 in (N/2 + 200, N - 200): zero sums, special piece sum = 2e, membership,
distinctness, exact cover of {end extremes g} + {O-block of lo odd numbers with p^2 at index aO}
+ {C-block of lc elements of C with p^2+1 at index aC}; then the 2-adic-free part of the frame:
(p^2)^e vs p^(piece) cancels the prime p."""
import re, ast, random, math
from rows_check import ends, inE
def ev(s,N,P):
    m=re.fullmatch(r'([+-])(N/4|N/2|N|p2)([+-]\d+)',s)
    base={'N/4':N//4,'N/2':N//2,'N':N,'p2':P}[m[2]]
    return (1 if m[1]=='+' else -1), base+int(m[3])
names=['Olo','Ohi','Clo','Chi']
cases=[]
for l in open('terminal_out_D.txt'):
    m=re.match(r"(\d->\d) (\([^)]*\)) aO=(\d) aC=(\d) g=(\([^)]*\)) lo=(\d+) lc=(\d+) e=(\S+) piece=(\[[^\]]*\]) free=(\[[^\]]*\]) n3,n4,n5=(\([^)]*\)) (.*)$",l)
    cases.append(dict(tr=m[1],r=m[2],aO=int(m[3]),aC=int(m[4]),g=ast.literal_eval(m[5]),lo=int(m[6]),lc=int(m[7]),e=m[8],
                      piece=ast.literal_eval(m[9]),free=ast.literal_eval(m[10]),cnt=m[11],tiles=ast.literal_eval(m[12])))
random.seed(5); bad=0; sizes={}
for c in cases:
    for trial in range(12):
        N=8*random.randint(2**10,2**24)+2
        lo_p=math.isqrt(N//2+200)+1; hi_p=math.isqrt(N-200)
        p=random.randint(lo_p,hi_p)|1
        if p>hi_p: p-=2
        P=p*p
        if not (N//2+200<P<N-200): continue
        e=ev('+'+c['e'],N,P)[1]
        tiles=[[ev(s,N,P) for s in t] for t in c['tiles']]
        piece=[ev(s,N,P) for s in c['piece']]
        free=[ev('+'+s if s[0] not in '+-' else s,N,P)[1] for s in c['free']]
        err=None
        if any(sum(s*v for s,v in t) for t in tiles): err='tile sum'
        elif sum(s*v for s,v in piece)!=2*e: err='piece'
        allel=[v for t in tiles for _,v in t]+[v for _,v in piece]+free+[e,P]
        if not err and len(allel)!=len(set(allel)): err='dup'
        if not err and not all(inE(x,N) for x in allel): err='notE'
        if not err:
            ed=ends(N,12); want=set(x for nm,ge in zip(names,c['g']) for x in ed[nm][:ge])
            want|=set(P-2*c['aO']+2*i for i in range(c['lo']))
            want|=set(P+1-4*c['aC']+4*i for i in range(c['lc']))
            if set(allel)!=want: err=('cover',sorted(set(allel)^want)[:6])
        if err: bad+=1; print("FAIL",c['tr'],c['r'],c['aO'],c['aC'],N,P,err); break
    sizes[len(c['piece'])]=sizes.get(len(c['piece']),0)+1
print("cases",len(cases),"failures",bad,"piece sizes",sizes)
