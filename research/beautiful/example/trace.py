#!/usr/bin/env python3
"""Generate research/beautiful/example/TRACE.md from the VERIFIED data files Example/*.lean.

Every number in the trace is read from a `def xxxD := <literal>` of a generated example file;
each such literal is tied to the Lean rules by a kernel-checked theorem in that file (see the
file header). The only arithmetic done here is presentation: D of a displayed block
(sum of offset * signed exponent), cells k*2^level, sums, digit counts of the two products.
Untrusted helper; usage:  python3 research/beautiful/example/trace.py > research/beautiful/example/TRACE.md
"""
import re
import sys
import os
sys.set_int_max_str_digits(1000000)

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")


def load(name):
    src = open(os.path.join(ROOT, "Example", name + ".lean"), encoding="utf-8").read()
    defs = {}
    for m in re.finditer(r"^def (\w+) : [^\n]*?:= (.*?)(?=\n\n)", src, re.S | re.M):
        nm, val = m.group(1), m.group(2).strip()
        if nm in ("startD", "useD", "ZD", "tblD", "tilesD", "tiling", "PN"):
            continue
        v = val.replace("true", "True").replace("false", "False").replace("⟨", "(").replace("⟩", ")")
        try:
            defs[nm] = eval(v)
        except Exception:
            pass
    pn = re.search(r"def PN : Params := ⟨(.*?)⟩", src).group(1)
    defs["PN"] = [int(x) for x in pn.split(",")]
    defs["_src"] = src
    return defs


def D(block):
    return sum(j * (e if s else -e) for j, (e, s) in enumerate(block))


def fmt_block(b):
    return "{" + ", ".join(f"{'+' if s else '−'}{e}" for e, s in b) + "}"


def sidestr(b):
    lhs = [e for e, s in b if s]
    rhs = [e for e, s in b if not s]
    return " + ".join(map(str, lhs)) + " = " + " + ".join(map(str, rhs))


def prodpow(ps):
    r = 1
    for a, b in ps:
        r *= a ** b
    return r


def run_elems(start, dominoes, step=2):
    """elements of a run of `dominoes` dominoes; O-runs have step 2, V-runs step 4"""
    return list(range(start, start + 2 * step * dominoes, step))


def trace(name, ver, n, out):
    d = load(name)
    N = 2 * n
    L = dict(d["layoutNums"])
    LL = dict(d["layoutLists"])
    LR = dict(d["layoutRuns"])
    cols = d["colsD"]
    exps = d["expsD"]
    O = [x for x in exps if x % 2 == 1]
    V = [x for x in exps if x % 2 == 0]
    W = out.append
    W(f"## {ver}, n = {n} (`Example/{name}.lean`)\n")
    W(f"Board `1..{N}`. Replay: `lake build Example.{name}`; the theorem `example_main` states the whole chain.\n")
    # step 1 columns
    W("### Step 1 — columns (bases) and the two chains (exponents)\n")
    W(f"A number is a **base** if its odd part `k` satisfies `4k ≤ N = {N}`; the bases form the columns "
      f"`k, 2k, 4k, …` (`k` odd, `k ≤ {N // 4}`). Every other number is an **exponent** "
      f"(theorem `exps_eq`): the chain **O** = odd numbers in `({N}/4, {N}]` ({len(O)} numbers: "
      f"{O[0]}, {O[1]}, …, {O[-1]}) and the chain **V** = numbers `≡ 2 (mod 4)` in `({N}/2, {N}]` "
      f"({len(V)} numbers: {', '.join(map(str, V))}).\n")
    W("| column k | cells (level 0, 1, …) | start level | usable height | head tile (height mod 4) |")
    W("|---|---|---|---|---|")
    head = {0: "none (quads only)", 1: "five", 2: "six", 3: "triple"}
    for (k, (st, us)) in cols:
        cells = []
        j = 0
        while k * 2 ** j <= N:
            c = k * 2 ** j
            if j < st or j >= st + us:
                cells.append(f"~~{c}~~")
            else:
                cells.append(str(c))
            j += 1
        W(f"| {k} | {' '.join(cells)} | {st} | {us} | {head[us % 4]} (`{us} ≡ {us % 4}`) |")
    W("")
    W("(~~struck~~ cells are not tiled: they belong to the pieces, step 9.) "
      f"Counts (theorem `layout_nums`): `m` = {L['m']} columns of odd usable height, of which "
      f"`F` = {L['F']} are `≡ 1` (fives) and `m − F` = {L['m'] - L['F']} are `≡ 3` (triples); "
      f"`H` = {L['H']} columns `≡ 2` (sixes). Residue flags of n = {n} (n mod 8 = {n % 8}): "
      f"ε = {L['ε']} (square piece), ι = {L['ι']} (1-triple), θ = {L['θ']} (top exponent N−1 is the loose one), "
      f"zv = {L['zv']} (loose exponent = top of W).\n")
    # step 2 slides
    W("### Step 2 — the three slides: how many triples are folded, how many slid\n")
    W(f"`σ = {L['σ']}` (least odd > N/4), `τ = {L['τ']}` (greatest odd ≤ N/2), "
      f"`S = {L['S']}` odd numbers in `[σ, τ]`.\n")
    W(f"* slide (h): `h = (S + m + ι) mod 2 = {L['h']}` — " + ("**inactive** (h = 0)" if L['h'] == 0 else "**active** (h = 1: the C-run's upper block starts one step later)") + ".")
    W(f"* C-run length `c = S − (m + ε + h + ι) = {L['c']}`; A-run length `a = m − ι − c = {L['a']}`.")
    if "t6" in L:
        W(f"* slide (t): `t6 = {L['t6']}` — " + ("**inactive** (the six block starts at `x0 − 1`)" if L['t6'] == 0 else "**active** (the six block starts at `x0 − 3`, second form of the six identity)") + f"; `x0 = {L['x0']}`, `y0 = {L['y0']}`.")
    else:
        W(f"* slide (t): does not exist in the free-sixes version; `x0 = {L['x0']}`.")
    W(f"* slide (top): θ = {L['θ']} — " + (f"the top exponent `N − 1 = {N - 1}` is taken out of the free runs (it is the loose exponent or in the 1-triple)" if L['θ'] == 1 else "inactive (N − 1 lies in the last free run)") + ".\n")
    # step 3 chains
    a, F, c = L['a'], L['F'], L['c']
    s_ = [L['σ'] + 2 * i for i in range(a)]
    v_ = [2 * L['σ'] + 4 * (a - 1 - i) for i in range(a)]
    W("### Step 3 — the fold (A-run) and the slide (C-run)\n")
    W(f"**Fold** (`a = {a}`): `s_i = σ + 2i`, `v_i = 2σ + 4(a − 1 − i)`, `b_i = s_i + v_i`:\n")
    W("| i | s_i | v_i | b_i = s_i + v_i | use |")
    W("|---|---|---|---|---|")
    for i in range(a):
        sw = d["T3D"][0][0] == (s_[F] + v_[F], False) if F < a else False
        swl = ("parity-switch slot (i = F): order switched to (b, v, s), **active**" if sw
               else "parity-switch slot (i = F): default order (s, b, v), switch **inactive**")
        use = "five (b + 4 instead of b)" if i < F else (f"triple, {swl}" if i == F else "triple")
        W(f"| {i} | {s_[i]} | {v_[i]} | {s_[i] + v_[i]} | {use} |")
    W("")
    cs0, cb0 = L['cS0'], L['cB0']
    W(f"**Slide** (`c = {c}`): `s′_j = {cs0} + 2j`, `b′_j = {cb0} + 2j`, `v′_j = s′_j + b′_j`: " +
      "; ".join(f"{cs0 + 2 * j} + {cb0 + 2 * j} = {cs0 + cb0 + 4 * j}" for j in range(c)) +
      f". Every C-triple has the same size `D = b′ − s′ = {cb0 - cs0}` (radius `{(cb0 - cs0) // 2}`).\n")
    if L['ε'] == 1:
        W(f"**Square** (ε = 1): `p = {L['p']}`, `e = σ + 2a = {L['e']}`: the piece `({L['p']}²)^{L['e']} = {L['p']}^{2 * L['e']}`; "
          f"`p² = {L['sq']}` is a hole in R1 at offset {L['holeOff']}" + (f"; its neighbours give the hole pair {LL['holePairs']}" if LL['holePairs'] else "") + ".\n")
    else:
        W("**Square**: inactive (ε = 0).\n")
    if L['ι'] == 1:
        W(f"**1-triple** (ι = 1): `{{1, N − 2 ‖ N − 1}}` = 1 + {N - 2} = {N - 1}.\n")
    else:
        W("**1-triple**: inactive (ι = 0).\n")
    # step 4 free runs
    W("### Step 4 — free runs and dominoes; the closure\n")
    W("Free runs `(start, number of dominoes)` after the hole and the window (theorem `layout_runs`):\n")
    for k, v in LR.items():
        W(f"* `{k}` = {v}" + ("  →  elements " + "; ".join(str(run_elems(st, dm, 4 if k == "Vs" else 2)) for st, dm in v if dm > 0) if v and k in ("Os", "Vs") else ""))
    W("")
    W(f"* window quad: `win = oDom0 mod 2 = {L['oDom0']} mod 2 = {L['win']}` — " + ("**inactive**" if L['win'] == 0 else "**active**") + ".")
    W(f"* AP quads (two consecutive O-dominoes `x, x+2, x+4, x+6`): starts `apA` = {LL['apA']}; "
      f"left-over O-dominoes `left2` = {LL['left2']} (paired into quads `{{x, x+2 ‖ y, y+2}}`); "
      f"pairs of difference 4 `pairs4` = {LL['pairs4']} (V-dominoes `{{x, x + 4}}` and the hole pair).")
    W(f"* re-cut: `recuts = {L['recuts']}` — " + ("**inactive**" if L['recuts'] == 0 else "**active** (AP quads cut into two pairs `{x, x+4}`, `{x+2, x+6}` for the fives)") + ".")
    if "sixPairs" in LL:
        W(f"* fives get the pairs {LL['fivePairs']}; the free sixes get the pairs {LL['sixPairs']} and the AP blocks {LL['sixBlocks']}.")
    else:
        W(f"* fives get the pairs (by lower element) {LL['fivePairs']}.")
    W(f"* the **bank** (AP quads kept as coins): {LL['bank']} (K = {len(LL['bank'])}).\n")
    # step 5 inventory
    W("### Step 5 — the tiles (inventory; theorems `T3_eq`, `T5_eq`, `T6_eq`, `Q_eq`)\n")
    W("Notation `{+x, −y, …}` = the exponents bottom to top, `+` = left side, `−` = right side.\n")
    W("| tile | entries | identity | D |")
    W("|---|---|---|---|")
    for nm, lab in (("T3D", "triple"), ("T5D", "five"), ("T6D", "six"), ("QD", "quad")):
        for b in d[nm]:
            W(f"| {lab} | {fmt_block(b)} | {sidestr(b)} | {D(b)} |")
    W("")
    # step 6 packing
    W("### Step 6 — packing (theorem `placement_eq`, `TileFrame.assign`)\n")
    W("Each column takes, in the order of the columns, the next head tile of its class (by usable height mod 4) and then the next quads:\n")
    W("| column k | usable height | canonical blocks |")
    W("|---|---|---|")
    for (k, (st, us)), bl in zip(cols, d["canonD"]):
        W(f"| {k} | {us} | " + " ".join(fmt_block(b) for b in bl) + " |")
    W("")
    # step 7 balance
    Fs = d["FsD"]
    sg = d.get("signsD")
    W("### Step 7 — balance: mirror against the running sum, the bank pays the rest\n")
    W("The tiles other than the bank's quads, sorted by |D| (largest first; theorem `Fs_eq`), each turned "
      "(mirrored: all signs flipped, D ↦ −D) against the running sum (`signs_eq`, `running_eq`):\n")
    W("| # | tile | \\|D\\| | sign | running sum after |")
    W("|---|---|---|---|---|")
    run = d.get("runningD")
    sgs = d.get("greedySignsD") or sg
    r = 0
    for i, b in enumerate(Fs):
        s = sgs[i]
        r += s * abs(D(b))
        W(f"| {i + 1} | {fmt_block(b)} | {abs(D(b))} | {'+' if s > 0 else '−'} | {r} |")
    W("")
    if "greedySignsD" in d:
        W(f"**VARIANT.** The greedy leaves {-r} with an empty bank. Signs used instead (exhaustive search): {sg}; "
          f"the sum of the turned sizes is then 0 (theorem `variant_residual`).\n")
    else:
        assert run is None or run[-1] == r
        W(f"Rest for the bank: `{-r}` (theorem `residual_eq`); coins (one per bank quad, values in "
          f"`0, ±6, ±8, ±10`; `coins_eq`): {d['coinsD']}; the bank quads in the orders with these D "
          f"(`bankQuads_eq`): " + ", ".join(f"{fmt_block(b)} (D = {D(b)})" for b in d["bankQuadsD"]) + ".\n")
    # step 8 final placement
    W("### Step 8 — the final picture (theorem `final_eq`)\n")
    W("| column k | tile as placed: cell^exponent (+ left, − right) | D |")
    W("|---|---|---|")
    totD = 0
    for (k, (st, us)), bl in zip(cols, d["finalD"]):
        lev = st
        for b in bl:
            ents = []
            for j, (e, s) in enumerate(b):
                ents.append(f"{'+' if s else '−'}{k * 2 ** (lev + j)}^{e}")
            totD += D(b)
            W(f"| {k} | {' '.join(ents)} | {D(b)} |")
            lev += len(b)
    W("")
    W(f"Sum of D over all tiles: {totD} (theorem `bal_ok`).\n")
    # step 9 pieces, products
    W("### Step 9 — pieces and the two products\n")
    for (lhs, rhs, dl, dr) in d["piecesD"]:
        W(f"* piece: {' · '.join(f'{a}^{b}' for a, b in lhs) or '1'} = {' · '.join(f'{a}^{b}' for a, b in rhs) or '1'}")
    lhs, rhs = d["lhsD"], d["rhsD"]
    P = prodpow(lhs)
    assert P == prodpow(rhs)
    W("")
    W("**Left side** (`lhsD`): " + " · ".join(f"{a}^{b}" for a, b in sorted(lhs)))
    W("")
    W("**Right side** (`rhsD`): " + " · ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    W("")
    W(f"Both products are the same {len(str(P))}-digit number (theorem `solution`: `valid` and `eqProd` "
      f"by `decide` against the original specification `PowerProducts.lean`).\n")


def main():
    out = []
    W = out.append
    W("# TRACE — the worked examples, step by step (agent EX, M4a)\n")
    W("**Every number below is read from a Lean data file that is kernel-checked against the rules** "
      "(`Example/<name>.lean`, generated by `research/beautiful/example/Gen.lean`, built with "
      "`lake build Example`; each `def …D` literal is the output of the exact Lean definitions of "
      "`Slide/Layout.lean` resp. `Free6/Layout.lean` by a theorem named in the step). This file is "
      "produced by `python3 research/beautiful/example/trace.py` from those files; it is a "
      "presentation, not a proof. Inactive steps are marked **inactive**; the close-ups at the end show them.\n")
    trace("Slide39", "slide design (three slides)", 39, out)
    W("---\n")
    trace("Free6_39", "free-sixes version", 39, out)
    W("---\n")
    W("## Close-ups for the steps inactive at n = 39 (all EXACT rules, all verified)\n")
    W("| file | n | n mod 8 | h | t6 | window | re-cut | square / hole pair | 1-triple | piece 1^z: z | K |")
    W("|---|---|---|---|---|---|---|---|---|---|---|")
    for name, n in (("Slide39", 39), ("Slide78", 78), ("Slide80", 80), ("Slide81", 81), ("Slide130", 130),
                    ("Free6_39", 39), ("Free6_54", 54), ("Free6_81", 81)):
        d = load(name)
        L = dict(d["layoutNums"])
        LL = dict(d["layoutLists"])
        pcs = d["piecesD"]
        loose = [p[0][0][1] for p in pcs if p[0] and p[0][0][0] == 1]
        W(f"| `Example/{name}.lean` | {n} | {n % 8} | {L['h']} | {L.get('t6', '—')} | {L['win']} | {L['recuts']} | "
          f"{'p = %d, hole pair %s' % (L['p'], LL['holePairs']) if L['ε'] else '—'} | {L['ι']} | "
          f"{loose[0] if loose else '—'} | {len(LL['bank'])} |")
    W("")
    W("Each close-up has the full step-by-step data in its file (same definitions as above); "
      "`python3 research/beautiful/example/trace.py --one <file> <n>` prints its trace. The two that "
      "together show every step inactive at n = 39 are traced in full below: n = 80 (slides (h), (t), "
      "window quad, re-cut, loose exponent = top of W) and n = 81 (square piece, hole, hole pair). "
      "n = 78 (piece 1^(2^t), n ≡ 6) and n = 130 (1-triple, n ≡ 2) are verified as well.\n")
    W("---\n")
    W("# Appendix A — close-up n = 80\n")
    trace("Slide80", "slide design (three slides)", 80, out)
    W("---\n")
    W("# Appendix B — close-up n = 81\n")
    trace("Slide81", "slide design (three slides)", 81, out)
    W("---\n")
    W("## Variant n = 22 (balance signs by search; NOT the exact rules)\n")
    W("`Example/Slide22_signs.lean`: layout, tiles and packing are the exact rules at n = 22 (F = H = 0: no "
      "fives, no sixes; n ≡ 6 mod 8: the piece 1^32); the bank is empty and the greedy leaves 2, so the "
      "exact rules fail; mirror signs found by exhaustive search balance it. "
      "Full trace:\n")
    trace("Slide22_signs", "VARIANT (signs by search) of the slide design", 22, out)
    print("\n".join(out))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--one":
        out = []
        trace(sys.argv[2], sys.argv[2], int(sys.argv[3]), out)
        print("\n".join(out))
    else:
        main()
