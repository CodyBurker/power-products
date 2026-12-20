"""End-to-end validation of the Lean layouts FC/Layout.lean and Coins/Layout.lean (agent LF).
A discovery tool, not a proof.

Reads from stdin the dump of `lake env lean --run FC/TestLayout.lean dump lo cnt [step]`
(or of `Coins/TestLayout.lean`):
    N n p dn up [e]        header (e = the exponent of the square, default n)
    C e0 e1 ...            crumbs, in the order of their cells 1, 2, 4, ...
    B e s e s ...          a block balanced by mirroring (exponent, sign 1/0), bottom cell first
    K x                    a bank quad {x, x+2, x+4, x+6}
    E
For each n it builds a solution exactly as the frame theorem does -- columns m >= 3: head by usable
height mod 4, then quads; column 1: crumbs, then quads (2^t is not a cell when up = 1); the square
(p^2)^e = p^(2e) when dn = 1; balance: the crumbs' torque is a fixed offset, greedy over the blocks
by decreasing |D|, then the bank -- and CHECKS IT EXACTLY against the original statement: the 2n
numbers are 1..2n, each once, n powers, and the two products are equal prime by prime.

Usage: ... dump lo cnt | python3 scripts/fc_verify.py [-q]
"""
import sys


class Fail(Exception):
    pass


def torque(tile):
    return sum(j * s * e for j, (e, s) in enumerate(tile))


def solve(n, p, dn, up, crumbs, blocks, bank, sq=None):
    N = 2 * n
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col, x = [], k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    r = len(crumbs)
    lhs, rhs = [], []
    col1 = cols[1][:-1] if up else cols[1]
    if r > len(col1):
        raise Fail("column 1: too many crumbs")
    for j, e in enumerate(crumbs):
        lhs.append((col1[j], e))
    E = sum(j * e for j, e in enumerate(crumbs))
    usable = {1: col1[r:]}
    for k in cols:
        if k >= 3:
            usable[k] = cols[k][1:] if (dn and k == p) else cols[k]
    if dn:
        if p not in cols or p < 3:
            raise Fail("square: p is not a column >= 3")
        if sq is None:
            sq = n
        lhs.append((p * p, sq))
        rhs.append((p, 2 * sq))
    pool = {3: [], 5: [], 6: [], 4: []}
    for b in blocks:
        if len(b) not in pool:
            raise Fail(f"block of length {len(b)}")
        pool[len(b)].append(('B', b))
    for x in bank:
        pool[4].append(('K', x))
    items = []
    for k in sorted(usable):
        cells = usable[k]
        L = len(cells)
        pos = 0
        if k >= 3 and L < 3:
            raise Fail(f"column {k}: usable height {L}")
        head = {0: None, 1: 5, 2: 6, 3: 3}[L % 4]
        if k == 1 and head is not None:
            raise Fail(f"column 1: usable height {L} is not a multiple of 4")
        if head is not None:
            if not pool[head]:
                raise Fail(f"no block of length {head} left for column {k}")
            items.append((cells[:head], pool[head].pop()))
            pos = head
        while pos < L:
            if not pool[4]:
                raise Fail(f"quads exhausted at column {k}")
            items.append((cells[pos:pos + 4], pool[4].pop()))
            pos += 4
        if pos != L:
            raise Fail(f"column {k} does not come out")
    for ln in pool:
        if pool[ln]:
            raise Fail(f"{len(pool[ln])} blocks of length {ln} left over")
    mirror = [(cells, it[1]) for cells, it in items if it[0] == 'B']
    coins = [(cells, it[1]) for cells, it in items if it[0] == 'K']
    mirror.sort(key=lambda ct: -abs(torque(ct[1])))
    rr = E
    placed = []
    for cells, tile in mirror:
        d = torque(tile)
        side = -1 if (rr > 0) == (d > 0) and d != 0 else 1
        rr += side * d
        placed.append((cells, tile, side))
    rem = -rr

    def reach(v, k):
        return v % 2 == 0 and abs(v) <= 10 * k and not (k == 1 and abs(v) in (2, 4)) and not (k == 0 and v)
    for idx, (cells, x) in enumerate(coins):
        left = len(coins) - idx - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reach(rem - cand, left):
                break
        else:
            raise Fail(f"bank: residual {rem} unreachable with {left + 1} coins")
        orders = {0: [(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)],
                  8: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
                  10: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
                  6: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}
        tile = orders[abs(cand)]
        placed.append((cells, tile, 1 if torque(tile) == cand else -1))
        rem -= cand
    if rem:
        raise Fail(f"bank: remainder {rem}")
    for cells, tile, side in placed:
        if len(cells) != len(tile):
            raise Fail("a block does not fit its cells")
        for cell, (e, s) in zip(cells, tile):
            (lhs if s * side > 0 else rhs).append((cell, e))
    return lhs, rhs


_spf = [0, 1]


def spf_upto(m):
    global _spf
    if len(_spf) > m:
        return
    s = list(range(m + 1))
    i = 2
    while i * i <= m:
        if s[i] == i:
            for j in range(i * i, m + 1, i):
                if s[j] == j:
                    s[j] = i
        i += 1
    _spf = s


def verify(n, lhs, rhs):
    """the original statement: 1..2n each once, n powers, equal products (prime by prime)"""
    N = 2 * n
    nums = [x for pr in lhs + rhs for x in pr]
    if len(lhs) + len(rhs) != n or sorted(nums) != list(range(1, N + 1)):
        return False
    spf_upto(N)
    acc = {}
    for sign, side in ((1, lhs), (-1, rhs)):
        for b, e in side:
            while b > 1:
                q = _spf[b]
                acc[q] = acc.get(q, 0) + sign * e
                b //= q
    return all(v == 0 for v in acc.values())


def main():
    quiet = '-q' in sys.argv
    ok = bad = 0
    fails = []
    cur = None
    for line in sys.stdin:
        t = line.split()
        if not t:
            continue
        if t[0] == 'N':
            cur = dict(n=int(t[1]), p=int(t[2]), dn=int(t[3]), up=int(t[4]), crumbs=[], blocks=[], bank=[],
                       sq=int(t[5]) if len(t) > 5 else None)
        elif t[0] == 'C':
            cur['crumbs'] = [int(x) for x in t[1:]]
        elif t[0] == 'B':
            v = [int(x) for x in t[1:]]
            cur['blocks'].append([(v[i], 1 if v[i + 1] else -1) for i in range(0, len(v), 2)])
        elif t[0] == 'K':
            cur['bank'].append(int(t[1]))
        elif t[0] == 'E':
            n = cur['n']
            try:
                lhs, rhs = solve(**cur)
                if not verify(n, lhs, rhs):
                    raise Fail("EXACT CHECK FAILED")
                ok += 1
                if not quiet:
                    print(f"{n} ok d={cur['up'] - cur['dn']} crumbs={len(cur['crumbs'])} bank={len(cur['bank'])}")
            except Fail as ex:
                bad += 1
                fails.append(n)
                print(f"{n} FAIL {ex}", flush=True)
            cur = None
    print(f"verified exactly: {ok} ok, {bad} failures" + (f"; failed n: {fails}" if fails else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
