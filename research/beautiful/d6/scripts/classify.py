"""Classify every n in [lo, hi] by the Lean Free Sixes rules (f6.py port): works?, first failing
spec field (order: Position6 fields, Parity6 fields, CoverSpec6=hnum, BankSpec6), all failing
fields, failing hypotheses of solution_of_inventory_unsorted (+hg).  One CSV line per n."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from f6 import evaluate
lo, hi = int(sys.argv[1]), int(sys.argv[2])
print('n,n8,works,first_spec_fail,position_fails,parity_fails,hyp_fails,countspec,bankspec,m,F,H,c,a,h,K')
for n in range(lo, hi + 1):
    p, r = evaluate(n)
    pos = [k for k, v in r['position'] if not v]
    par = [k for k, v in r['parity'] if not v]
    hyp = [k for k, v in r['hyp'] if not v]
    seq = pos + par + (['hnum'] if 'hnum' in hyp else []) + ([] if r['bank'] else ['BankSpec6'])
    first = seq[0] if seq else '-'
    print(f"{n},{n%8},{int(r['works'])},{first},{'|'.join(pos)},{'|'.join(par)},{'|'.join(hyp)},"
          f"{int(r['count'])},{int(r['bank'])},{p.m},{p.F},{p.H},{p.c},{p.a},{p.h},{len(p.bank)}", flush=True)
