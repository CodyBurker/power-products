"""Agent R: own check of B's doubling-correction claim (EXACT.md §3 step (2)):
Delta = H(N') - 2H(N) has <= 3*popcount(N)+4 entries; total height changes by <= 2.
Columns: odd k, 4k <= N; height #{i>=0: k 2^i <= N}; column 1: height floor(log2 N) (cell 1 excluded).
Parent of odd k' is (k'+1)/2 if k'=1 mod 4 else (k'-1)/2."""
import sys
def cols(N):
    d={}
    for k in range(1,N//4+1,2):
        if k==1: d[1]=N.bit_length()-1
        else:
            h=0;x=k
            while x<=N: h+=1;x*=2
            d[k]=h
    return d
def parent(k): return (k+1)//2 if k%4==1 else (k-1)//2
def main():
  worst=0;worstT=0;bad=[]
  for N in range(16,int(sys.argv[1]),2):
      P=cols(N)
      for Np in (2*N,2*N+2):
          C=cols(Np)
          entries=0
          for k,h in P.items():
              for kc in (2*k-1,2*k+1):
                  if C.get(kc)!=h: entries+=1
          for kc in C:
              if parent(kc) not in P: entries+=1
          tot=sum(C.values())-2*sum(P.values())
          bound=3*bin(N).count('1')+4
          worst=max(worst,entries-bound); worstT=max(worstT,abs(tot))
          if entries>bound or abs(tot)>2: bad.append((N,Np,entries,bound,tot))
  print("max(entries-bound)",worst,"max|total change|",worstT,"violations",len(bad),bad[:10])

if __name__=="__main__": main()