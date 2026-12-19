"""Independent total for n = 8: CP-SAT enumeration per base set B (all 8-subsets of
{1..16} minus the forced exponents 7, 11, 13, 14; no other pruning)."""
import itertools
from crosscheck8 import cpcount
U=[1,2,3,4,5,6,8,9,10,12,15,16]
tot=0
for B in itertools.combinations(U,8):
    c,st=cpcount(list(B)); assert st in ('OPTIMAL','INFEASIBLE'), st
    tot+=c
print('n=8 total (labelled sides, base-1 once):', tot)
