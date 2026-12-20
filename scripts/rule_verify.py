"""Exact check of the solutions of CoinsN/Layout.lean (balance by rule; agent LF).
A discovery tool, not a proof.

Reads from stdin the dump of `lake env lean --run CoinsN/TestLayout.lean dump lo cnt [step]`:
    N n p dn up e          header (e = the exponent of the square (p^2)^e = p^(2e), used if dn = 1)
    C e0 e1 ...            crumbs, in the order of their cells 1, 2, 4, ...; sides + - + - ...
    B e s e s ...          a block WITH ITS SIDES (exponent, sign 1/0), bottom cell first
    E
For each n it packs the columns as the frame theorem does (columns m >= 3: head by usable height
mod 4, then quads; column 1: crumbs, then quads, possibly none; 2^t is not a cell when up = 1)
and CHECKS THE RESULT EXACTLY against the original statement: the 2n numbers are 1..2n, each
once, n powers, and the two products are equal prime by prime. NOTHING IS BALANCED HERE: the
sides are those of the dump.

Usage: ... dump lo cnt | python3 scripts/rule_verify.py [-q]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fc_verify import Fail, verify  # noqa: E402


def solve(n, p, dn, up, sq, crumbs, blocks):
    N = 2 * n
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col, x = [], k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    lhs, rhs = [], []
    col1 = cols[1][:-1] if up else cols[1]
    r = len(crumbs)
    if r > len(col1):
        raise Fail("column 1: too many crumbs")
    for j, e in enumerate(crumbs):
        (lhs if j % 2 == 0 else rhs).append((col1[j], e))
    usable = {1: col1[r:]}
    for k in cols:
        if k >= 3:
            usable[k] = cols[k][1:] if (dn and k == p) else cols[k]
    if dn:
        if p not in cols or p < 3:
            raise Fail("square: p is not a column >= 3")
        lhs.append((p * p, sq))
        rhs.append((p, 2 * sq))
    pool = {3: [], 5: [], 6: [], 4: []}
    for b in blocks:
        if len(b) not in pool:
            raise Fail(f"block of length {len(b)}")
        pool[len(b)].append(b)
    for k in sorted(usable):
        cells = usable[k]
        L = len(cells)
        pos = 0
        if k >= 3 and L < 3:
            raise Fail(f"column {k}: usable height {L}")
        head = {0: None, 1: 5, 2: 6, 3: 3}[L % 4]
        if k == 1 and head is not None:
            raise Fail(f"column 1: usable height {L} is not a multiple of 4")
        tiles = []
        if head is not None:
            if not pool[head]:
                raise Fail(f"no block of length {head} left for column {k}")
            tiles.append((cells[:head], pool[head].pop(0)))
            pos = head
        while pos < L:
            if not pool[4]:
                raise Fail(f"quads exhausted at column {k}")
            tiles.append((cells[pos:pos + 4], pool[4].pop(0)))
            pos += 4
        for cs, tile in tiles:
            if len(cs) != len(tile):
                raise Fail("a block does not fit its cells")
            for cell, (e, s) in zip(cs, tile):
                (lhs if s > 0 else rhs).append((cell, e))
    for ln in pool:
        if pool[ln]:
            raise Fail(f"{len(pool[ln])} blocks of length {ln} left over")
    return lhs, rhs


def main():
    quiet = '-q' in sys.argv
    show = '--show' in sys.argv
    ok = bad = 0
    fails = []
    cur = None
    for line in sys.stdin:
        t = line.split()
        if not t:
            continue
        if t[0] == 'N':
            cur = dict(n=int(t[1]), p=int(t[2]), dn=int(t[3]), up=int(t[4]), sq=int(t[5]), crumbs=[], blocks=[])
        elif t[0] == 'C':
            cur['crumbs'] = [int(x) for x in t[1:]]
        elif t[0] == 'B':
            v = [int(x) for x in t[1:]]
            cur['blocks'].append([(v[i], 1 if v[i + 1] else -1) for i in range(0, len(v), 2)])
        elif t[0] == 'E':
            n = cur['n']
            try:
                lhs, rhs = solve(**cur)
                if not verify(n, lhs, rhs):
                    raise Fail("EXACT CHECK FAILED")
                ok += 1
                if not quiet:
                    print(f"{n} ok d={cur['up'] - cur['dn']} crumbs={len(cur['crumbs'])} blocks={len(cur['blocks'])}")
                if show:
                    print("  " + " · ".join(f"{a}^{b}" for a, b in sorted(lhs)))
                    print("  = " + " · ".join(f"{a}^{b}" for a, b in sorted(rhs)))
            except Fail as ex:
                bad += 1
                fails.append(n)
                print(f"{n} FAIL {ex}", flush=True)
            cur = None
    print(f"verified exactly: {ok} ok, {bad} failures" + (f"; failed n: {fails}" if fails else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
