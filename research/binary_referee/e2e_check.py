"""End-to-end semantic check, independent of the Lean interface: turn a Layout (my Design L v4
builder, or A's Lean partition assigned to columns) into actual pairs (base, exponent) on two
sides, choose flips greedily (largest size first), and verify directly
  (1) bases and exponents together are exactly 1..2n,
  (2) for EVERY prime q: sum of v_q(base)*exponent over the left side = over the right side,
i.e. prod a^b (left) = prod a^b (right).   Guards against a misread convention in lean_defs*.py.
usage: e2e_check.py n [n ...]
"""
import sys
from collections import defaultdict
import lean_defs_v3 as LD
import design_l as DL
import designL_lean as X


def spf_sieve(M):
    spf = list(range(M + 1))
    i = 2
    while i * i <= M:
        if spf[i] == i:
            for j in range(i * i, M + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def items_of_layout(n, L):
    """list of items; an item is a list of (base, exponent, is_left)"""
    items = []
    for k in LD.colKeys(n):
        pos = LD.colStart(n, L, k)
        for g in L['groups'].get(k, []):
            it = []
            for e, b in g:
                it.append((k * 2 ** pos, e, b))
                pos += 1
            items.append(it)
        assert pos == LD.colLen(n, k), (k, pos)
    pos = LD.start1(n)
    for e in L['junk']:
        items.append([(2 ** pos, e, True)])
        pos += 1
    assert pos == LD.colLen(n, 1)
    if n % 4 == 1:
        j, e = L['j'], L['e']
        items.append([(j * j, e, True), (j, 2 * e, False)])
    return items


def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


def check(n, L, label):
    N = 2 * n
    items = items_of_layout(n, L)
    nums = sorted(x for it in items for (b, e, s) in it for x in (b, e))
    perm_ok = nums == list(range(1, N + 1))
    defect = [sum((v2(b) * e) * (-1 if s else 1) for b, e, s in it) for it in items]
    order = sorted(range(len(items)), key=lambda i: -abs(defect[i]))
    t = 0
    flip = [False] * len(items)
    for i in order:
        d = defect[i]
        if abs(t + d) <= abs(t - d):
            t += d
        else:
            t -= d
            flip[i] = True
    spf = spf_sieve(N)
    bal = defaultdict(int)
    for i, it in enumerate(items):
        for b, e, s in it:
            left = s != flip[i]
            x = b
            while x > 1:
                q = spf[x]
                c = 0
                while x % q == 0:
                    x //= q
                    c += 1
                bal[q] += c * e if left else -c * e
    badp = sorted(q for q, v in bal.items() if v != 0)
    nl = sum(1 for i, it in enumerate(items) for b, e, s in it if s != flip[i])
    print(n, n % 4, label, "perm", perm_ok, "pairs", len(nums) // 2, "left pairs", nl, "2-adic residual", t,
          "unbalanced primes", badp[:6], "SOLUTION" if (perm_ok and not badp) else "NOT A SOLUTION", flush=True)


def lean_layout(n):
    """A's Lean partition (designL_lean.py) assigned to columns by demanded sizes"""
    d, P, raw, needSw = X.designL(n)
    pool = defaultdict(list)
    for g in P['groups']:
        pool[len(g)].append(g)
    groups = {}
    for k in LD.colKeys(n):
        groups[k] = [pool[z].pop() for z in P['demand'][k]]
    assert not any(pool.values())
    return dict(groups=groups, junk=P['junk'], j=P['j'], e=P['e'])


if __name__ == "__main__":
    DL.VERSION = 4
    for n in map(int, sys.argv[1:]):
        Lay, info, ct = DL.build(n)
        sizes = LD.layoutSizes(n, Lay)
        if sum(sizes) % 2:
            done = False
            for k, gs in Lay['groups'].items():
                for i, g in enumerate(gs):
                    if any(g is t for t in ct):
                        (s, _), (v, _), (b, _) = g
                        gs[i] = [(v, False), (b, True), (s, True)]
                        done = True
                        break
                if done:
                    break
        check(n, Lay, "referee-builder")
        check(n, lean_layout(n), "A-lean-defs   ")
