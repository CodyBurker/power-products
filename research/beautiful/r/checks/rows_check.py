"""Agent R: independent exact check of D2's 16 gadget rows (rows_out.txt) on every N' of the row's class
in [lo, hi]: zero sum, membership in E(N') (or the number 1), distinctness, exact cover of the extreme g_e
elements of the four ends + the eighth-site block, and room for R reserve run quads per end and 2R per
side of each site, all disjoint.  Element symbols 'aN/b+c' mean floor(aN/b)+c (D's sym2)."""
import re, ast, sys
def val(s,N):
    if s=='1': return 1
    m=re.fullmatch(r'(\d*)N(?:/(\d+))?([+-]\d+)',s)
    a=int(m[1]) if m[1] else 1; b=int(m[2]) if m[2] else 1
    return a*N//b+int(m[3])
def ends(N,k):
    A=N//4+1; A+= (A%2==0)
    Clo=N//2+1
    while Clo%4!=2: Clo+=1
    Chi=N
    while Chi%4!=2: Chi-=1
    return {'Olo':[A+2*i for i in range(k)],'Ohi':[N-1-2*i for i in range(k)],'Clo':[Clo+4*i for i in range(k)],'Chi':[Chi-4*i for i in range(k)]}
def inE(x,N): return (x%2==1 and 4*x>N and x<=N) or (x%4==2 and 2*x>N and x<=N)
rows=[]
for l in open('rows_out_D.txt'):
    m=re.match(r"pc=(\d) t=(\d) cc=(\d) r=(\([^)]*\)) N'mod(\d+)=(\d+) g=(\([^)]*\)) sites=(\([^)]*\)).*free=(\[[^\]]*\]) tiles=(.*)$",l)
    rows.append(dict(pc=int(m[1]),t=int(m[2]),cc=int(m[3]),mod=int(m[5]),cl=int(m[6]),g=ast.literal_eval(m[7]),sites=ast.literal_eval(m[8]),free=ast.literal_eval(m[9]),tiles=ast.literal_eval(m[10])))
def main():
  lo,hi,R=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
  names=['Olo','Ohi','Clo','Chi']
  for row in rows:
      fails=[]; n=0
      for N in range(lo,hi):
          if N%row['mod']!=row['cl']: continue
          n+=1; err=None
          tiles=[[(1 if s[0]=='+' else -1, val(s[1:],N)) for s in t] for t in row['tiles']]
          free=[val(s,N) for s in row['free']]
          els=[v for t in tiles for _,v in t]+free
          if any(sum(s*v for s,v in t) for t in tiles): err='sum'
          elif len(els)!=len(set(els)): err='dup'
          elif any(not (x==1 or inE(x,N)) for x in els): err='notE'
          else:
              ed=ends(N,max(row['g'])+4*R)
              want=set()
              for e,ge in zip(names,row['g']): want|=set(ed[e][:ge])
              site=sorted(x for x in els if x!=1 and x not in want)
              if len(site)!=sum(row['sites']): err=('site count',site)
              else:
                  # site elements: consecutive odd (5N/8 block) or consecutive C (7N/8 block)
                  if row['sites'][0]:
                      blk=[x for x in site if x%2]; 
                      if len(blk)!=row['sites'][0] or blk!=list(range(blk[0],blk[0]+2*len(blk),2)): err=('5/8 block',blk)
                      else:
                          resv=list(range(blk[0]-2*8*R,blk[0],2))+list(range(blk[-1]+2,blk[-1]+2+2*8*R,2))
                  else: resv=[]
                  if row['sites'][1]:
                      blk=[x for x in site if x%2==0]
                      if len(blk)!=row['sites'][1] or blk!=list(range(blk[0],blk[0]+4*len(blk),4)): err=('7/8 block',blk)
                      else: resv+=list(range(blk[0]-4*8*R,blk[0],4))+list(range(blk[-1]+4,blk[-1]+4+4*8*R,4))
                  if not err:
                      allw=list(want|set(site))
                      for e,ge in zip(names,row['g']): allw+=ed[e][ge:ge+4*R]
                      allw+=resv
                      if len(allw)!=len(set(allw)) or any(not inE(x,N) for x in allw if x!=1): err='windows overlap / leave E'
                      elif set(x for x in els if x!=1)!=want|set(site): err='cover'
          if err: fails.append((N,err))
      print("%d->%d T%d g=%s sites=%s: %d sizes, %d fail, last fail %s"%(row['pc'],row['cc'],row['t'],row['g'],row['sites'],n,len(fails),fails[-1] if fails else None))

if __name__=="__main__": main()
