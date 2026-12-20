#!/usr/bin/env python3
"""Agent N, round 2.  Reads agent EX's kernel-checked example files (branch exp/example-lean,
`Example/*.lean`, theorem `example_main` in each) and compares them with my own evaluation of the
Lean layouts (data/lean_dump_n*.txt, lean/Dump.lean) completed by scripts/from_lean.py.

  ex_data.py extract    read the files with `git show origin/exp/example-lean:Example/<F>.lean`
                        and write the literals to data/ex_verified.json (with the commit hash)
  ex_data.py compare    compare data/ex_verified.json with from_lean.py on the dumps; exact
                        re-check of every (lhs, rhs) of EX against the original statement

The literals in EX's files are each the right-hand side of a Lean theorem (`T3_eq`, `final_eq`,
`lhs_eq`, ...), so data/ex_verified.json is LEAN-verified data; this script is only a reader.
"""
import ast
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
JSON = os.path.join(HERE, 'data', 'ex_verified.json')
BRANCH = 'origin/exp/example-lean'
FILES = [('Slide39', 39, 'S'), ('Slide78', 78, 'S'), ('Slide80', 80, 'S'), ('Slide81', 81, 'S'),
         ('Slide130', 130, 'S'), ('Free6_39', 39, 'F'), ('Free6_54', 54, 'F'), ('Free6_81', 81, 'F')]
NAMES = ['colsD', 'expsD', 'layoutNums', 'layoutLists', 'layoutRuns', 'T3D', 'T5D', 'T6D', 'QD',
         'QrestD', 'FlD', 'QaD', 'bankD', 'canonD', 'FsD', 'signsD', 'runningD', 'coinsD',
         'bankQuadsD', 'finalD', 'lhsD', 'rhsD']


def lit(s):
    s = s.replace('true', 'True').replace('false', 'False')
    return ast.literal_eval(s)


def extract():
    commit = subprocess.check_output(['git', 'rev-parse', BRANCH], cwd=HERE, text=True).strip()
    out = {'commit': commit, 'files': {}}
    for name, n, v in FILES:
        src = subprocess.check_output(['git', 'show', f'{BRANCH}:Example/{name}.lean'], cwd=HERE, text=True)
        # join continuation lines of a definition
        rec = {'n': n, 'version': v}
        for nm in NAMES:
            m = re.search(r'^def %s : [^\n]*? :=(.*?)(?=^\s*$)' % nm, src, re.S | re.M)
            assert m, (name, nm)
            rec[nm] = lit(" ".join(m[1].split()))
        m = re.search(r'theorem residual_eq : residual FsD = (-?\d+)', src)
        rec['residual'] = int(m[1])
        m = re.search(r'^def PN : Params := ⟨(.*?)⟩', src, re.M)
        rec['PN'] = [int(x) for x in m[1].split(',')]
        m = re.search(r'^def piecesD : List Piece := (.*)$', src, re.M)
        rec['piecesD'] = m[1].strip()
        rec['has_example_main'] = 'theorem example_main' in src
        rec['has_general_route'] = 'theorem general_route' in src
        out['files'][name] = rec
    json.dump(out, open(JSON, 'w'), indent=0, sort_keys=True)
    print("wrote", JSON, "from", commit)


def load():
    return json.load(open(JSON))


def tup(b):
    return [tuple(x) for x in b]


def compare():
    sys.path.insert(0, os.path.dirname(__file__))
    from from_lean import load as dload, complete, D
    ex = load()
    print(f"EX's verified data: exp/example-lean @ {ex['commit'][:7]}")
    bad = 0
    for name, n, v in FILES:
        r = ex['files'][name]
        d = dload(os.path.join(HERE, 'data', f'lean_dump_n{n}.txt'))
        c = complete(d, v)
        checks = {}
        g = lambda k: d[v + '.' + k]
        checks['T3'] = [tup(b) for b in r['T3D']] == [list(b) for b in g('T3')]
        checks['T5'] = [tup(b) for b in r['T5D']] == [list(b) for b in g('T5')]
        checks['T6'] = [tup(b) for b in r['T6D']] == [list(b) for b in g('T6')]
        checks['Qrest'] = [tup(b) for b in r['QrestD']] == [list(b) for b in g('Qrest')]
        checks['Qa'] = [tup(b) for b in r['QaD']] == [list(b) for b in g('Qa')]
        checks['bank'] = r['bankD'] == list(g('bank'))
        mine_final = [[list(fb) for _, _, fb in blocks] for _, _, _, _, blocks in c['placed']]
        checks['placement+signs (final)'] = [[tup(b) for b in col] for col in r['finalD']] == mine_final
        checks['greedy order'] = [tup(b) for b in r['FsD']] == [list(b) for b, _, _, _ in c['trace']]
        checks['running'] = r['runningD'][1:] == [run for _, _, _, run in c['trace']]
        checks['residual'] = r['residual'] == -c['residual']
        checks['coins'] = r['coinsD'] == [cc for _, cc, _ in c['coins']]
        checks['lhs'] = sorted(tup(r['lhsD'])) == sorted(c['lhs'])
        checks['rhs'] = sorted(tup(r['rhsD'])) == sorted(c['rhs'])
        # independent exact check of EX's two sides against the original statement
        nums = sorted(x for p in r['lhsD'] + r['rhsD'] for x in p)
        P = Q = 1
        for a, b in r['lhsD']:
            P *= a ** b
        for a, b in r['rhsD']:
            Q *= a ** b
        checks['EX sides: every number once, n pairs'] = nums == list(range(1, 2 * n + 1)) and \
            len(r['lhsD']) + len(r['rhsD']) == n
        checks['EX sides: equal products'] = P == Q
        fails = [k for k, ok in checks.items() if not ok]
        bad += len(fails)
        print(f"{name}: n = {n}, {len(str(P))} digits, max|D| = {max(abs(D(tup(b))) for b in r['FlD'])}, "
              f"K = {len(r['bankD'])}, residual {r['residual']}, coins {r['coinsD']}: "
              + ("all %d comparisons agree" % len(checks) if not fails else "DIFFER: " + ", ".join(fails)))
    print("total differences:", bad)
    return bad


if __name__ == "__main__":
    if sys.argv[1] == 'extract':
        extract()
    else:
        sys.exit(1 if compare() else 0)
