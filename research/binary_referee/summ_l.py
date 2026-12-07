"""Summarise a design_l.py log (one dict per line)."""
import ast
import sys

rows = []
for line in open(sys.argv[1]):
    rows.append(ast.literal_eval(line[:line.rindex('[')].strip()))
print(len(rows), "rows")
for d in rows:
    if 'BUILD_FAIL' in d:
        print(d)
        continue
    f = {k: v for k, v in d['failed'].items() if k != 'bank2'}
    tag = 'FAILED' if f else ('ok(except bank2)' if d['failed'] else 'ok')
    print(d['n'], d['r'], tag, f, 'ones', d['ones'], 'm4', d['m4'], 'lv', d['levels'],
          't1-4c', d['tier1_minus_4c'], 'tot/max', round(d['total'] / d['maxsize'], 2),
          'gap', d['complete_gap'], 'junk', d['natjunk'], 'sur', d['surplus'], 'runs', d['nruns'],
          'named', d['named_runs_ok'], 'p', d['p'], 'K8>=bound', d['K8'] >= d['K8_bound'],
          'L1', d['L1'], 'sw', d['switched'])
