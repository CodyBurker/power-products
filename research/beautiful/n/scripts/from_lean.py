#!/usr/bin/env python3
"""Agent N. Complete a solution from the inventory computed by the Lean definitions.

Input: the output of `lean/Dump.lean N` (the executable definitions of Slide/Layout.lean at
exp/slide-lean 1d9d65b and Free6/Layout.lean at exp/free6-lean 2307610, evaluated by Lean).
This script adds only what the Lean proof leaves to existence statements:
  * placement: the rule of LN's `assign` (LN/Inventory.lean): columns in increasing order, one
    head tile by (usable height mod 4) from the front of T3/T5/T6, then quads from the front of
    Q = Qrest ++ Qa;
  * sides: blocks of Fl sorted by decreasing |D| (stable, as LN's `sortByD`), each one put
    against the running sum (`greedy`), the bank's AP quads pay the remainder (`bank`).
It checks the greedy hypothesis `hg` of `solution_of_inventory` and the ORIGINAL statement
(1..2n each once, n pairs, equal products as big integers).  A discovery tool, not a proof.

usage: from_lean.py DUMPFILE {S|F} [--text]
"""
import ast
import math
import sys as _sys
_sys.set_int_max_str_digits(0)
import sys


def load(path):
    d = {}
    for line in open(path):
        if ' = ' not in line:
            continue
        k, v = line.rstrip('\n').split(' = ', 1)
        if k.endswith('.fail'):
            d[k] = [x.strip() for x in v.strip('[]').split(',') if x.strip()]
        else:
            d[k] = ast.literal_eval(v.replace('true', 'True').replace('false', 'False'))
    return d


def D(block):
    return sum(j * (e if s else -e) for j, (e, s) in enumerate(block))


def ssum(block):
    return sum(e if s else -e for e, s in block)


AP = {0: lambda x: [(x + 2, False), (x, True), (x + 6, True), (x + 4, False)],
      6: lambda x: [(x + 4, False), (x, True), (x + 6, True), (x + 2, False)],
      8: lambda x: [(x, True), (x + 2, False), (x + 4, False), (x + 6, True)],
      10: lambda x: [(x, True), (x + 4, False), (x + 2, False), (x + 6, True)]}


BANK_TWO = {-10: (-10, -10), -9: (-8, -10), -8: (-6, -10), -7: (-6, -8), -6: (-6, -6),
            -5: (0, -10), -4: (0, -8), -3: (0, -6), -2: (6, -10), -1: (6, -8), 0: (0, 0),
            1: (-6, 8), 2: (-6, 10), 3: (0, 6), 4: (0, 8), 5: (0, 10), 6: (6, 6), 7: (6, 8),
            8: (6, 10), 9: (8, 10), 10: (10, 10)}


def bank_coins(K, t):
    """EX's `bankCoins` (mirror of `TileFrame.bank` / `bank_two`); None outside its domain"""
    if t % 2 or abs(t) > 10 * K:
        return None
    if K >= 3:
        if 10 * (K - 1) < t:
            return [10] + bank_coins(K - 1, t - 10)
        if t < -10 * (K - 1):
            return [-10] + bank_coins(K - 1, t + 10)
        return [0] + bank_coins(K - 1, t)
    return list(BANK_TWO[t // 2])


def flip(b):
    return [(e, not s) for e, s in b]


def complete(d, design):
    """returns dict with columns (list of (k, start, [tiles])), sides, lhs, rhs, checks"""
    g = lambda k: d[design + '.' + k]
    n = d['n']
    T3, T5, T6 = list(g('T3')), list(g('T5')), list(g('T6'))
    Qrest, Qa, bank = list(g('Qrest')), list(g('Qa')), list(g('bank'))
    Q = Qrest + Qa
    Fl = T3 + T5 + T6 + Qrest
    assert all(ssum(b) == 0 for b in Fl + Qa)
    # --- assign
    cols = []
    t3, t5, t6, q = list(T3), list(T5), list(T6), list(Q)
    for k, (ht, (st, use)) in d['cols']:
        blocks = []
        r = use % 4
        src = {1: t5, 2: t6, 3: t3}.get(r)
        if src is not None:
            blocks.append(src.pop(0))
        for _ in range((use - sum(len(b) for b in blocks)) // 4):
            blocks.append(q.pop(0))
        assert sum(len(b) for b in blocks) == use, (k, use)
        cols.append((k, ht, st, use, blocks))
    assert not (t3 or t5 or t6 or q)
    # --- greedy on Fl sorted by decreasing |D| (stable)
    order = sorted(Fl, key=lambda b: -abs(D(b)))
    K = len(bank)
    hg = all(abs(D(order[i])) <= 10 * K + sum(abs(D(b)) for b in order[i + 1:])
             for i in range(len(order)))
    hsmall = d['M'] <= 10 * K + sum(abs(D(b)) for b in Fl if abs(D(b)) <= 10 * K)
    hpar = sum(D(b) for b in Fl) % 2 == 0
    # greedy and bank exactly as agent EX's computable mirror of the Lean existence proofs
    # (`Example/Basic.lean` on exp/example-lean: greedySigns, orientB, bankTwo, bankCoins,
    # apOrderFor): running sum r >= 0 -> the next tile contributes -|D|, else +|D|.
    run = 0
    trace = []
    final = {}
    for b in order:
        dd = D(b)
        sgn = -1 if run >= 0 else 1
        turned = sgn * abs(dd) != dd
        bb = flip(b) if turned else b
        run += D(bb)
        trace.append((b, dd, turned, run))
        final[id(b)] = bb
    rem = -run
    values = bank_coins(K, rem) if K >= 2 else None
    if values is None or sum(values) != rem or len(values) != K:
        # outside the proof's hypotheses (K < 2 or |rem| > 10K): fall back to a search
        values = []
        r2 = rem

        def reach(v, k):
            return v % 2 == 0 and abs(v) <= 10 * k and not (k == 1 and abs(v) in (2, 4)) and not (k == 0 and v)
        for idx in range(K):
            left = K - idx - 1
            for cand in (10, -10, 8, -8, 6, -6, 0):
                if reach(r2 - cand, left):
                    break
            else:
                raise SystemExit("bank: unreachable")
            values.append(cand)
            r2 -= cand
    coins = []
    for x, cand in zip(bank, values):
        b = AP[abs(cand)](x)
        if D(b) != cand:
            b = flip(b)
        assert D(b) == cand
        coins.append((x, cand, b))
        rem -= cand
    assert rem == 0
    coin_of = {x: b for x, _, b in coins}
    qa_final = {id(blk): coin_of[x] for blk, x in zip(Qa, bank)}
    # --- pairs
    lhs, rhs = [], []
    placed = []
    for k, ht, st, use, blocks in cols:
        lev = st
        out = []
        for blk in blocks:
            fb = final.get(id(blk)) or qa_final[id(blk)]
            cells = [k * 2 ** (lev + j) for j in range(len(fb))]
            for cell, (e, s) in zip(cells, fb):
                (lhs if s else rhs).append((cell, e))
            out.append((lev, blk, fb))
            lev += len(fb)
        placed.append((k, ht, st, use, out))
    for pl, pr in d['pieces']:
        lhs += pl
        rhs += pr
    ok_perm = sorted(x for pr in lhs + rhs for x in pr) == list(range(1, 2 * n + 1)) and len(lhs) + len(rhs) == n
    P = Qv = 1
    if not globals().get('_NO_PRODUCT'):       # set by hole_for_window.py for large n
        for a, b in lhs:
            P *= a ** b
        for a, b in rhs:
            Qv *= a ** b
    return dict(n=n, placed=placed, trace=trace, coins=coins, lhs=lhs, rhs=rhs, K=K,
                hg=hg, hsmall=hsmall, hpar=hpar, ok_perm=ok_perm, ok_prod=(P == Qv),
                residual=run, digits=len(str(P)),
                fail=g('fail'))


def fmt(b):
    return " ".join(f"{e}{'+' if s else '−'}" for e, s in b)


def text(d, design):
    r = complete(d, design)
    name = {'S': 'three-slide (Slide/Layout.lean)', 'F': 'free sixes (Free6/Layout.lean)'}[design]
    out = [f"n = {r['n']}, {name}",
           f"Lean checks failing (of the 17 hypotheses of solution_of_inventory_unsorted + specs): {r['fail']}",
           f"greedy hypothesis hg (solution_of_inventory): {r['hg']}; hsmall: {r['hsmall']}; hpar: {r['hpar']}",
           "columns (odd part k; cells bottom-up; each tile: exponents bottom-up with side, D of the tile as defined, turned?):"]
    turned = {id(b): t for b, _, t, _ in r['trace']}
    for k, ht, st, use, blocks in r['placed']:
        out.append(f"  column {k}: height {ht}, start level {st}, usable {use}")
        for lev, blk, fb in blocks:
            cells = [k * 2 ** (lev + j) for j in range(len(fb))]
            kind = {3: 'triple', 4: 'quad', 5: 'five', 6: 'six'}[len(fb)]
            t = turned.get(id(blk))
            tag = 'coin' if t is None else ('turned' if t else 'as defined')
            out.append(f"    {kind:6} cells {cells}: {fmt(fb)}   D = {D(fb):+d} ({tag})")
    out.append("greedy trace (tile as defined, D, turned, running sum):")
    for b, dd, t, run in r['trace']:
        out.append(f"    {fmt(b):40} D = {dd:+4d}  {'turned' if t else '      '}  running {run:+d}")
    out.append(f"residual {r['residual']:+d}; bank of {r['K']} coins pays: " +
               ", ".join(f"coin at {x}: {c:+d}" for x, c, _ in r['coins']))
    out.append("pieces: " + str(d['pieces']))
    out.append("LHS: " + " · ".join(f"{a}^{b}" for a, b in sorted(r['lhs'])))
    out.append("RHS: " + " · ".join(f"{a}^{b}" for a, b in sorted(r['rhs'])))
    out.append(f"original statement: every number of 1..{2 * r['n']} once in {r['n']} pairs: {r['ok_perm']}; "
               f"equal products (big integers, {r['digits']} digits): {r['ok_prod']}")
    return "\n".join(out)


if __name__ == "__main__":
    d = load(sys.argv[1])
    print(text(d, sys.argv[2]))
