import itertools
from math import prod
# n=32 cold hand design
n=32
L=[(18,42),(22,46),(26,50),(30,54),(5,39),(40,41),(7,57),(56,59)]
R=[(9,25),(36,17),(11,27),(44,19),(13,21),(52,29),(15,23),(60,31),(10,37),(20,43),(14,55),(28,61)]
def v2(x):
    k=0
    while x%2==0: x//=2;k+=1
    return k
def bal(L,R): return sum(v2(a)*b for a,b in L)-sum(v2(a)*b for a,b in R)
print('balance so far',bal(L,R))
five=([33,34,35],[49,53])
free=[38,58,62,45,47,51,63]
col3=[3,6,12,24,48]
best=None
sols=[]
for perm5 in itertools.permutations(range(5)):
    # rows for elements 33,34,35 (side +) and 49,53 (side -)
    els=five[0]+five[1]
    c3=sum((1 if i<3 else -1)*perm5[i]*els[i] for i in range(5))
    for sgn5 in (1,-1):
        t=sgn5*c3
        # column 1: choose exponent for base 1 (dropped), others on rows 1..6 with signs
        for drop in free:
            rest=[x for x in free if x!=drop]
            for perm in itertools.permutations(rest):
                # signs: meet in the middle not needed: 64 options
                for mask in range(64):
                    tot=t+sum((1 if mask>>i&1 else -1)*(i+1)*perm[i] for i in range(6))
                    if tot==0:
                        sols.append((perm5,sgn5,drop,perm,mask))
                        break
                if sols: break
            if sols: break
        if sols: break
    if sols: break
perm5,sgn5,drop,perm,mask=sols[0]
els=five[0]+five[1]
for i in range(5):
    s=(1 if i<3 else -1)*sgn5
    (L if s>0 else R).append((col3[perm5[i]],els[i]))
for i in range(6):
    (L if mask>>i&1 else R).append((2**(i+1),perm[i]))
L.append((1,drop))
print('L',sorted(L)); print('R',sorted(R))
flat=sorted([x for p in L+R for x in p])
assert flat==list(range(1,2*n+1))
assert prod(a**b for a,b in L)==prod(a**b for a,b in R)
print('VERIFIED n=32, pairs',len(L)+len(R))
