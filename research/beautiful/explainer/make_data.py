#!/usr/bin/env python3
"""Animator data for the explainer, generated from the verified literals.

Sources (read with `git show`, nothing is recomputed by search):
  * exp/example-coins @ a12a6ee : Example/CoinsRule.lean  (LEAN_MAP §4b) -- n = 11, 14, 22, 37, 48
  * origin/master            : PowerProducts.lean, `certified_n_3`   -- the warm-up n = 3
  * master research/beautiful/review/cold_coins_rule/build.py      -- ILLUSTRATION ONLY (n = 4096
    ladder occupancy for the "room" scene; TESTED, not a Lean literal)

Every literal is re-checked here with exact integer arithmetic (permutation of 1..2n, equal
prime exponents, equal products, zero column sums, total torque 0).  Output: data_*.json next to
this script.  Run from the repository root:
    .venv/bin/python research/beautiful/explainer/make_data.py
"""
import json, math, os, re, subprocess, sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
EX_COMMIT = "a12a6ee"
EX_FILE = "Example/CoinsRule.lean"


def git_show(rev, path):
    return subprocess.run(["git", "show", f"{rev}:{path}"], capture_output=True, text=True,
                          check=True).stdout


def odd_part(m):
    j = 0
    while m % 2 == 0:
        m //= 2; j += 1
    return m, j


def factor(m):
    f = Counter(); q = 2
    while q * q <= m:
        while m % q == 0:
            f[q] += 1; m //= q
        q += 1
    if m > 1:
        f[m] += 1
    return f


def parse_pairs(s):
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", s)]


def parse_blocks(s):
    out = []
    for blk in re.findall(r"\[((?:\(\d+, (?:true|false)\)(?:, )?)+)\]", s):
        out.append([(int(e), side == "true") for e, side in re.findall(r"\((\d+), (true|false)\)", blk)])
    return out


def section(src, n):
    a = src.index(f"namespace N{n}\n")
    b = src.index(f"end N{n}", a)
    return src[a:b]


def grab(sec, pat):
    m = re.search(pat, sec, re.S)
    if not m:
        raise ValueError(pat)
    return m.group(1)


def check_solution(n, lhs, rhs):
    N = 2 * n
    used = sorted([x for p in lhs + rhs for x in p])
    assert used == list(range(1, N + 1)), "not a permutation of 1..2n"
    bal = Counter()
    for side, pw in ((1, lhs), (-1, rhs)):
        for b, e in pw:
            for q, k in factor(b).items():
                bal[q] += side * k * e
    assert all(v == 0 for v in bal.values()), bal
    L = math.prod(b ** e for b, e in lhs); R = math.prod(b ** e for b, e in rhs)
    assert L == R
    prime_count = {}
    for q in sorted({q for b, _ in lhs + rhs for q in factor(b)}):
        prime_count[str(q)] = {
            "left": sum(e * factor(b)[q] for b, e in lhs),
            "right": sum(e * factor(b)[q] for b, e in rhs)}
    return {"product_digits": len(str(L)), "prime_exponents": prime_count}


def columns_of(lhs, rhs):
    cols = defaultdict(list)
    for side, pw in (("L", lhs), ("R", rhs)):
        for b, e in pw:
            k, j = odd_part(b)
            cols[k].append({"cell": b, "level": j, "exp": e, "side": side})
    out = {}
    for k in sorted(cols):
        cells = sorted(cols[k], key=lambda c: c["level"])
        s = sum((c["exp"] if c["side"] == "L" else -c["exp"]) for c in cells)
        tq = sum(c["level"] * (c["exp"] if c["side"] == "L" else -c["exp"]) for c in cells)
        out[str(k)] = {"cells": cells, "signed_sum": s, "torque": tq}
    return out


def block_torque(blk):
    return sum(i * (e if s else -e) for i, (e, s) in enumerate(blk))


def build_verified(src, n):
    sec = section(src, n)
    lay = [int(x) for x in grab(sec, r"layNums %d = \[([^\]]*)\]" % n).split(",")]
    rule = [int(x) for x in grab(sec, r"ruleNums %d = \[([^\]]*)\]" % n).split(",")]
    cr = [int(x) for x in grab(sec, r"cr \(params %d\) = \[([^\]]*)\]" % n).split(",")]
    LRD = parse_blocks(grab(sec, r"def LRD : List Block := (\[.*?\]\])\n"))
    tq = [int(x) for x in grab(sec, r"torques_eq : LRD.map \(wsum 0\) = \[([^\]]*)\]").split(",")]
    lhs = parse_pairs(grab(sec, r"def lhsD : List \(ℕ × ℕ\) := (\[.*?\])\n"))
    rhs = parse_pairs(grab(sec, r"def rhsD : List \(ℕ × ℕ\) := (\[.*?\])\n"))
    assert [block_torque(b) for b in LRD] == tq, "torque literal mismatch"
    d, sigma, p, T, F, H, Delta, nbank, storque = lay
    R0, sw, R1, notes, change, ncoins = rule
    N = 2 * n
    kinds = ["triple"] * T + ["five"] * F + ["six"] * H
    kinds += ["quad"] * (len(LRD) - len(kinds))
    blocks = []
    for i, (b, k) in enumerate(zip(LRD, kinds)):
        mem = [e for e, _ in b]
        if k == "quad":
            srt = sorted(mem)
            diffs = {srt[1] - srt[0], srt[3] - srt[2]}
            k = "coin" if srt[2] - srt[1] in diffs and len(diffs) == 1 else "domino_quad"
        blocks.append({"index": i, "kind": k,
                       "members_bottom_to_top": [{"exp": e, "side": "L" if s else "R"} for e, s in b],
                       "signed_sum": sum(e if s else -e for e, s in b),
                       "torque": block_torque(b)})
    for blk in blocks:
        assert blk["signed_sum"] == 0
    # crumbs: on column 1, cell 2^j for the j-th crumb, left on even levels
    crumbs = [{"exp": e, "cell": 2 ** j, "level": j, "side": "L" if j % 2 == 0 else "R",
               "torque": (1 if j % 2 == 0 else -1) * j * e} for j, e in enumerate(cr)]
    assert sum(c["torque"] for c in crumbs) == storque
    for c in crumbs:
        assert (c["cell"], c["exp"]) in (lhs if c["side"] == "L" else rhs), c
    chk = check_solution(n, lhs, rhs)
    cols = columns_of(lhs, rhs)
    # board roles
    exps = {e for _, e in lhs + rhs}
    roles = {}
    for m in range(1, N + 1):
        k, j = odd_part(m)
        if m in exps:
            lad = "O" if m % 2 else "V"
            roles[m] = {"role": "exponent", "ladder": lad}
        else:
            roles[m] = {"role": "base", "column": k, "level": j}
    for blk in blocks:
        for mm in blk["members_bottom_to_top"]:
            roles[mm["exp"]]["tile"] = f'{blk["kind"]}#{blk["index"]}'
    for c in crumbs:
        roles[c["exp"]]["tile"] = "crumb"
    square = None
    if d == -1:
        square = {"lhs": [p * p, sigma], "rhs": [p, 2 * sigma]}
        assert (p * p, sigma) in lhs + rhs and (p, 2 * sigma) in lhs + rhs
        roles[sigma]["tile"] = roles[2 * sigma]["tile"] = "square_pair"
        roles[p * p] = {"role": "base", "square_pair": True}
        roles[p]["square_pair"] = True
    if d == 1:
        t = N.bit_length() - 1
        assert 2 ** t in cr
    assert all("tile" in r for r in roles.values() if r["role"] == "exponent"), \
        [m for m, r in roles.items() if r["role"] == "exponent" and "tile" not in r]
    O = [m for m in range(1, N + 1) if m % 2 and 4 * m > N]
    V = [2 * m for m in range(1, n + 1) if m % 2 and 4 * m > N]
    total = sum(c["torque"] for c in cols.values())
    assert total == 0
    return {
        "n": n, "N": N,
        "source": {"branch": "exp/example-coins", "commit": EX_COMMIT, "file": EX_FILE,
                   "namespace": f"PowerProducts.Example.CoinsRule.N{n}",
                   "theorems": ["example_main", "lay_eq", "rule_eq", "cr_eq", "LR_eq",
                                "torques_eq", "lhs_eq", "rhs_eq", "solution"],
                   "status": "LEAN literals; re-checked exactly by make_data.py"},
        "layout": {"d": d, "sigma": sigma, "p": p, "T": T, "F": F, "H": H, "Delta": Delta,
                   "bank_coins": nbank, "crumb_torque": storque},
        "rule": {"R0": R0, "switch": bool(sw), "R1": R1, "notes": notes,
                 "change_after_notes": change, "coins_paying": ncoins},
        "ladder_O": O, "ladder_V": V,
        "blocks_with_final_sides": blocks, "crumbs": crumbs, "square_pair": square,
        "lhs": lhs, "rhs": rhs, "columns": cols, "board_roles": {str(k): v for k, v in roles.items()},
        "checks": chk,
    }


def n3():
    src = git_show("origin/master", "PowerProducts.lean")
    m = re.search(r"theorem certified_n_3.*?lhs := (\[.*?\]),\s*rhs := (\[.*?\])", src, re.S)
    lhs, rhs = parse_pairs(m.group(1)), parse_pairs(m.group(2))
    return {"n": 3, "source": {"branch": "master", "file": "PowerProducts.lean",
                               "theorem": "certified_n_3", "status": "LEAN certificate (spec file)"},
            "lhs": lhs, "rhs": rhs, "checks": check_solution(3, lhs, rhs)}


def room_illustration(n=4096):
    """Ladder occupancy at n = 4096 from the Coins/Layout formulas, cross-checked with the cold
    reviewer's builder (build.py). ILLUSTRATION (TESTED), not a Lean literal."""
    sys.path.insert(0, os.path.join("research", "beautiful", "review", "cold_coins_rule"))
    import build as B
    lines = []
    B.build(n, log=lines.append)
    N = 2 * n
    O = [m for m in range(1, N + 1) if m % 2 and 4 * m > N]
    V = [2 * m for m in range(1, n + 1) if m % 2 and 4 * m > N]
    hdr = dict(kv.split("=") for kv in lines[0].split()[0:])
    T, F, H, Dl, a0, b0 = (int(hdr[k]) for k in ("T", "F", "H", "Delta", "a0", "b0"))
    A = a0 + Dl + 2 * T
    de = a0 + 2 * Dl + 2 * T + 6 * F
    X = de - 4
    seg = lambda lo, hi, step: [lo, hi, (hi - lo) // step + 1]
    out = {
        "n": n, "N": N, "T": T, "F": F, "H": H, "Delta": Dl,
        "status": "ILLUSTRATION / TESTED (builder of review/cold_coins_rule, Coins/Layout formulas)",
        "O": {"bottom": O[0], "top": O[-1], "members": len(O),
              "x_strip": seg(a0, a0 + 2 * (T - 1), 2),
              "y_strip": seg(a0 + Dl, a0 + Dl + 2 * (T - 1), 2),
              "fives_abc": seg(A, A + 6 * F - 2, 2),
              "six_O_dominoes": seg(X - 8 * H + 4, X + 2, 2) if H else None,
              "fives_d": seg(de, de + 2 * (F - 1), 2)},
        "V": {"bottom": V[0], "top": V[-1], "members": len(V),
              "six_V_dominoes": seg(b0, b0 + 8 * (H - 1) + 4, 4) if H else None,
              "triples_w": seg(b0 + Dl, b0 + Dl + 4 * (T - 1), 4),
              "fives_w": seg(b0 + Dl + 4 * T, b0 + Dl + 4 * T + 4 * (F - 1), 4)},
        "builder_log": lines,
    }
    top_used = out["V"]["fives_w"][1]
    out["V"]["free_above_fives_w"] = (V[-1] - top_used) // 4
    return out


# Every tile whose sides are quoted in EXPLAINER_SCRIPT.md / MANIM_PLAN.md, bottom to top, with
# the torque quoted there. final=True: must equal a Lean block of LRD (final sides) exactly.
QUOTED = [
    (11, "7L 18R 11L", 4, True), (11, "9R 22L 13R", -4, True), (11, "17R 15L 21L 19R", 0, True),
    (22, "13L 34R 21L", 8, False), (22, "27R 29L 31L 33R", -8, True), (22, "39R 35L 41L 37R", 6, True),
    (37, "21R 54L 33R", -12, True),
    (48, "25L 62R 37L", 12, False), (48, "35R 82L 47R", -12, False), (48, "82L 35R 47R", -129, True),
    (48, "25R 62L 37R", -12, True), (48, "49L 67R 51L 86R 53L", -11, True),
    (48, "50R 54L 65R 63L 61R 59L", 164, True), (48, "57R 55L 95L 93R", -34, True),
    (48, "69R 73L 71L 75R", -10, True), (48, "81R 77L 83L 79R", 6, True),
]
# generic O-coin orders of MANIM_PLAN S13 (levels of x, x+2, x+4, x+6; positive orders with signs
# + - - +, negative orders = the same levels with all sides swapped, as in Lean's coinB)
COIN_ORDERS = {0: (1, 0, 3, 2), 6: (1, 3, 0, 2), 8: (0, 1, 2, 3), 10: (0, 2, 1, 3)}


def check_quoted(datas):
    for n, txt, tq, final in QUOTED:
        mem = [(int(t[:-1]), t[-1] == "L") for t in txt.split()]
        assert block_torque(mem) == tq, (n, txt, block_torque(mem), tq)
        assert sum(e if s_ else -e for e, s_ in mem) == 0, (n, txt)
        if final:
            blocks = [[(m["exp"], m["side"] == "L") for m in b["members_bottom_to_top"]]
                      for b in datas[n]["blocks_with_final_sides"]]
            assert mem in blocks, (n, txt, "not a Lean block with these sides")
    for x in range(3, 200, 2):
        for t, lv in COIN_ORDERS.items():
            for sgn in (1, -1):
                mem = [None] * 4
                for k in range(4):
                    mem[lv[k]] = (x + 2 * k, ((1, -1, -1, 1)[k] * sgn) > 0)
                assert block_torque(mem) == sgn * t, (x, t, sgn)
    print("quoted tiles and coin orders: OK", len(QUOTED))


def main():
    os.chdir(subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True,
                            text=True, check=True).stdout.strip())
    src = git_show(EX_COMMIT, EX_FILE)
    outs = {"data_n3.json": n3()}
    for n in (11, 14, 22, 37, 48):
        outs[f"data_n{n}.json"] = build_verified(src, n)
    check_quoted({n: outs[f"data_n{n}.json"] for n in (11, 14, 22, 37, 48)})
    outs["data_room_n4096.json"] = room_illustration()
    for name, obj in outs.items():
        with open(os.path.join(HERE, name), "w") as f:
            json.dump(obj, f, indent=1)
        print("wrote", name)
    # short summary for the script author
    for n in (11, 14, 22, 37, 48):
        o = outs[f"data_n{n}.json"]
        print(n, o["layout"], o["rule"], "digits", o["checks"]["product_digits"])
    o = outs["data_n11.json"]
    print("n=11 primes", o["checks"]["prime_exponents"])
    for k, c in o["columns"].items():
        print("  col", k, [(x["cell"], x["exp"], x["side"]) for x in c["cells"]], c["signed_sum"], c["torque"])
    r = outs["data_room_n4096.json"]
    print("room", json.dumps({k: r[k] for k in ("O", "V")}))


if __name__ == "__main__":
    main()
