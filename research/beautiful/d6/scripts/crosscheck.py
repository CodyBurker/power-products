"""Cross-check f6.py (Python port) against N's Lean evaluation data/lean_rules_work_3_4095.txt
(copied from origin/exp/beauty-n:research/beautiful/n/data/, produced by n/lean/Dump.lean)."""
import re, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from f6 import evaluate
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
bad = 0; cnt = 0
lo, hi = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (3, 4095)
for line in open(os.path.join(HERE, 'data', 'lean_rules_work_3_4095.txt')):
    mm = re.match(r'(\d+) slide=(\w+) free6=(\w+) slideFail=\[(.*?)\] free6Fail=\[(.*?)\]', line)
    n = int(mm[1])
    if not lo <= n <= hi:
        continue
    works = mm[3] == 'true'
    lean = set(x.strip() for x in mm[5].split(',') if x.strip())
    p, r = evaluate(n)
    fails = set(k for k, v in r['hyp'] if not v and k != 'hg')
    if not r['count']: fails.add('CountSpec')
    if 'huse' in fails: fails.add('PackSpec')
    if 'hcount' in fails: fails.add('BoardSpec')
    if not all(v for _, v in r['position']): fails.add('PositionSpec6')
    if not all(v for _, v in r['parity']): fails.add('ParitySpec6')
    if not r['bank']: fails.add('BankSpec6')
    cnt += 1
    if fails != lean or works != r['works']:
        bad += 1
        print(n, 'lean', works, sorted(lean), 'py', r['works'], sorted(fails))
print(f'crosscheck {lo}..{hi}: {cnt} values, {bad} mismatches')
