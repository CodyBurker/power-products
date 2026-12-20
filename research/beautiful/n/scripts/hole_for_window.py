#!/usr/bin/env python3
"""Agent N, round 2.  EXPERIMENT for M4_COMPARISON.md section 5.1 (TESTED, not part of a proof).

Question: can the hole pair do the window quad's job?  In the classes where the loose exponent
is N - 1 (n = 1, 4, 7 mod 8) and the dominoes of track O are odd in number (n = 9, 12, 15 mod 16),
take N - 3 as the loose exponent; its neighbours {N - 5, N - 1} are a pair of difference 4; no
window quad.  Everything else as in the path (scripts/path_rules.py with alt=True), completed by
the same placement, scale and purse as the verified examples (scripts/from_lean.py).

usage: hole_for_window.py LO HI EXACT_UP_TO
  for every n in [LO, HI], both variants: every number once, n pairs, every tile's signed sum 0,
  total torque 0 (with Moves 2 and 6 that is the equality of the products), the scale's
  condition; for n <= EXACT_UP_TO also the two products as exact integers.
"""
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
import from_lean  # noqa: E402
from path_rules import rules  # noqa: E402

AP8 = from_lean.AP[8]


def build(n, variant, alt):
    r = rules(n, variant, alt=alt)
    pieces = [([(1, pc[1])], []) if pc[0] == 'loose' else ([(pc[1] ** 2, pc[2])], [(pc[1], 2 * pc[2])])
              for pc in r['pieces']]
    d = {'n': n, 'cols': r['cols'], 'pieces': pieces, 'M': 6 * n}
    for k in ('T3', 'T5', 'T6', 'Qrest', 'bank'):
        d[variant + '.' + k] = r[k]
    d[variant + '.Qa'] = [AP8(x) for x in r['bank']]
    d[variant + '.fail'] = []
    return r, d


def additive_ok(c, n):
    nums = sorted(x for pr in c['lhs'] + c['rhs'] for x in pr)
    if nums != list(range(1, 2 * n + 1)) or len(c['lhs']) + len(c['rhs']) != n:
        return False
    tot = 0
    for k, ht, st, use, blocks in c['placed']:
        lev = st
        for _, _, fb in blocks:
            if from_lean.ssum(fb) != 0:
                return False
            tot += sum((lev + j) * (e if s else -e) for j, (e, s) in enumerate(fb))
            lev += len(fb)
    return tot == 0


def main(lo, hi, exact):
    stats = {}
    for n in range(lo, hi + 1):
        for v in 'SF':
            # sanity: without alt the same pipeline must give a solution (it is the verified one)
            st = stats.setdefault((v, n % 16), dict(base=0, base_ok=0, alt=0, ok=0, fail=[]))
            from_lean._NO_PRODUCT = n > exact
            try:
                r0, d0 = build(n, v, False)
                c0 = from_lean.complete(d0, v)
                st['base'] += 1
                st['base_ok'] += additive_ok(c0, n) and c0['ok_prod']
            except (AssertionError, SystemExit):
                continue
            try:
                r, d = build(n, v, True)
            except AssertionError as ex:
                st['fail'].append((n, str(ex)))
                continue
            if not r['used_alt']:
                continue
            st['alt'] += 1
            assert not r['window'] and r0['window']
            try:
                c = from_lean.complete(d, v)
                good = additive_ok(c, n) and c['hg'] and c['hpar'] and c['ok_prod']
            except (AssertionError, SystemExit) as ex:
                good = False
            if good:
                st['ok'] += 1
            else:
                st['fail'].append(n)
    print(f"n in [{lo}, {hi}]; products as exact integers for n <= {exact}, additive check beyond")
    for (v, r16), st in sorted(stats.items()):
        print(f"  {'three-slide' if v == 'S' else 'free sixes '} n = {r16:2d} mod 16: rules apply {st['base']} "
              f"(solution ok {st['base_ok']}); window replaced by the hole pair at N - 3: {st['alt']}, "
              f"solution ok {st['ok']}" + (f", failures {st['fail'][:8]}" if st['fail'] else ""))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
