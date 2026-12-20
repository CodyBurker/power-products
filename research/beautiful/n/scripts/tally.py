#!/usr/bin/env python3
"""Agent N.  The tally of a discovery path, item by item and mechanism by mechanism.

Reads the tags of the free-sixes path from the single source scripts/make_paths.py, attaches to
every tag the mechanism(s) it belongs to (table MECH below, by move and position), checks that
every tag is assigned and that the totals are the published ones, and writes
data/tally_free_sixes.md (the item list, the table by mechanism, the ranking).

usage: tally.py        (run from research/beautiful/n)
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(__file__))
import make_paths  # noqa: E402

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
V = 'F'

NAMES = {
    'FR': 'frame: columns, who is a base, count of bases, shapes by height',
    'FA': 'two families (fold, slide) and the split a / c',
    'FI': 'fives',
    'SI': 'sixes',
    'RU': 'runs and closure (gaps, dominoes, parity of the gaps, cover)',
    'WI': 'window quad',
    'RE': 're-cuts and the order of service',
    'SQ': 'square, hole, hole pair',
    'T1': '1-triple 1 + (N − 2) = N − 1',
    'P2': '1^(2^t)',
    'LZ': 'loose exponent z',
    'BG': 'balance: scale (greedy) and torque bounds',
    'BB': 'balance: purse (bank)',
    'BS': 'balance: change of order (switch)',
    'RO': 'room inequalities and column statistics',
    'SM': 'small n',
}
ORDER = list(NAMES)

# (move, kind, index among the tags of that kind in that move) -> {mechanism: share}
MECH = {
    (2, 'CHOICE', 0): {'FR': 1},
    (3, 'CHOICE', 0): {'FR': 1},
    (3, 'MISSING', 0): {'FR': 1},
    (4, 'HIDDEN', 0): {'FR': 1},
    (5, 'CHOICE', 0): {'LZ': 1},
    (5, 'EXCEPTION', 0): {'SQ': 1},
    (5, 'EXCEPTION', 1): {'T1': 1},
    (5, 'EXCEPTION', 2): {'P2': 1},
    (5, 'CONSTANT', 0): {'T1': Fr(1, 2), 'P2': Fr(1, 2)},
    (5, 'HIDDEN', 0): {'SQ': Fr(1, 4), 'T1': Fr(1, 4), 'P2': Fr(1, 4), 'LZ': Fr(1, 4)},
    (7, 'CHOICE', 0): {'FI': Fr(1, 2), 'SI': Fr(1, 2)},
    (7, 'HIDDEN', 0): {'RO': 1},
    (7, 'HIDDEN', 1): {'FR': Fr(1, 2), 'SQ': Fr(1, 2)},
    (9, 'CHOICE', 0): {'FA': 1},
    (9, 'CHOICE', 1): {'FA': 1},
    (9, 'MISSING', 0): {'FA': 1},
    (9, 'MISSING', 1): {'FA': 1},
    (10, 'CHOICE', 0): {'FA': 1},
    (11, 'CHOICE', 0): {'FI': 1},
    (11, 'CHOICE', 1): {'FI': 1},
    (12, 'CHOICE', 0): {'SI': 1},
    (14, 'CHOICE', 0): {'FA': Fr(1, 2), 'RU': Fr(1, 2)},
    (15, 'EXCEPTION', 0): {'LZ': 1},
    (15, 'CONSTANT', 0): {'LZ': 1},
    (15, 'HIDDEN', 0): {'LZ': Fr(1, 2), 'RU': Fr(1, 2)},
    (15, 'MISSING', 0): {'LZ': 1},
    (16, 'EXCEPTION', 0): {'SQ': 1},
    (16, 'CHOICE', 0): {'SQ': 1},
    (16, 'CHOICE', 1): {'SQ': 1},
    (16, 'HIDDEN', 0): {'SQ': Fr(1, 2), 'RO': Fr(1, 2)},
    (17, 'EXCEPTION', 0): {'WI': 1},
    (17, 'EXCEPTION', 1): {'WI': 1},
    (17, 'EXCEPTION', 2): {'RE': 1},
    (17, 'CHOICE', 0): {'RE': Fr(1, 3), 'FI': Fr(1, 3), 'SI': Fr(1, 3)},
    (17, 'HIDDEN', 0): {'WI': Fr(1, 2), 'RU': Fr(1, 2)},
    (17, 'MISSING', 0): {'WI': 1},
    (18, 'HIDDEN', 0): {'RU': 1},
    (19, 'HIDDEN', 0): {'RO': 1},
    (19, 'CONSTANT', 0): {'RO': Fr(1, 2), 'SM': Fr(1, 2)},
    (19, 'MISSING', 0): {'RO': Fr(1, 2), 'SM': Fr(1, 2)},
    (21, 'CONSTANT', 0): {'BB': 1},
    (21, 'CONSTANT', 1): {'BG': Fr(1, 2), 'BB': Fr(1, 2)},
    (21, 'EXCEPTION', 0): {'BS': 1},
    (21, 'CHOICE', 0): {'BS': 1},
    (21, 'CHOICE', 1): {'BG': 1},
    (21, 'HIDDEN', 0): {'BB': Fr(1, 2), 'RO': Fr(1, 2)},
    (21, 'HIDDEN', 1): {'BG': 1},
    (22, 'HIDDEN', 0): {'SM': 1},
    (22, 'MISSING', 0): {'SM': 1},
}
KINDS = ['CHOICE', 'CONSTANT', 'EXCEPTION', 'HIDDEN']


def items():
    out = []
    for i, m in enumerate(make_paths.M, 1):
        seen = {}
        tags = make_paths.pick(m['tags'], V) + [('MISSING', t) for t in m['missing']]
        for kind, txt in tags:
            j = seen.get(kind, 0)
            seen[kind] = j + 1
            key = (i, kind, j)
            assert key in MECH, key
            assert sum(MECH[key].values()) == 1, key
            out.append((i, m['title'], kind, " ".join(txt.split()), MECH[key]))
    assert len(out) == len(MECH)
    return out


def f(x):
    x = Fr(x)
    if x.denominator == 1:
        return str(x.numerator)
    return f"{float(x):.2f}".rstrip('0')


def main():
    its = items()
    tot = {k: sum(1 for it in its if it[2] == k) for k in KINDS + ['MISSING']}
    assert (tot['CHOICE'], tot['CONSTANT'], tot['EXCEPTION'], tot['HIDDEN'], tot['MISSING']) == (16, 5, 9, 12, 7), tot
    lines = ["## 5. The 42 items of Free Sixes (and 7 missing links), each with its mechanism", "",
             "Mechanism codes:", ""]
    lines += [f"- **{a}** — {NAMES[a]}" for a in ORDER]
    lines += ["", "A share is written after the code when an item belongs to several mechanisms "
              "(the shares of an item add up to 1). The move numbers are those of `PATH_FREE_SIXES.md`, "
              "where the full text of each item is.", "",
              "| # | move | kind | item | mechanism(s) |", "|---|---|---|---|---|"]
    for kind in KINDS + ['MISSING']:
        k = 0
        for i, title, kd, txt, mech in its:
            if kd != kind:
                continue
            k += 1
            short = txt if len(txt) <= 150 else txt[:147].rsplit(' ', 1)[0] + " …"
            short = short.replace('|', '\\|')
            ms = "; ".join(a + (f" {f(s)}" if s != 1 else "") for a, s in mech.items())
            lines.append(f"| {kind[:2]}{k} | {i} | {kind} | {short} | {ms} |")
    table = {a: {k: Fr(0) for k in KINDS + ['MISSING']} for a in ORDER}
    for i, title, kd, txt, mech in its:
        for a, s in mech.items():
            table[a][kd] += s
    rank = sorted(ORDER, key=lambda a: -sum(table[a][k] for k in KINDS))
    lines += ["", "## 6. The tally by mechanism, ranked", "",
              "Total = choices + constants + exceptions + hidden (shares added); missing links are "
              "listed but not in the total.", "",
              "| rank | code | mechanism | choices | constants | exceptions | hidden | **total** | missing |",
              "|---|---|---|---|---|---|---|---|---|"]
    for r, a in enumerate(rank, 1):
        t = table[a]
        lines.append(f"| {r} | {a} | {NAMES[a]} | {f(t['CHOICE'])} | {f(t['CONSTANT'])} | {f(t['EXCEPTION'])} | "
                     f"{f(t['HIDDEN'])} | **{f(sum(t[k] for k in KINDS))}** | {f(t['MISSING'])} |")
    lines.append(f"| | | **all** | {tot['CHOICE']} | {tot['CONSTANT']} | {tot['EXCEPTION']} | {tot['HIDDEN']} | "
                 f"**{sum(tot[k] for k in KINDS)}** | {tot['MISSING']} |")
    groups = {'the three count gadgets and the loose exponent (SQ + T1 + P2 + LZ)': ['SQ', 'T1', 'P2', 'LZ'],
              'balance (BG + BB + BS)': ['BG', 'BB', 'BS'],
              'leftover management (RU + WI + RE)': ['RU', 'WI', 'RE'],
              'making the rigid tiles (FA + FI + SI)': ['FA', 'FI', 'SI'],
              'room and small n (RO + SM)': ['RO', 'SM'],
              'frame (FR)': ['FR']}
    lines += ["", "## 7. The same, in six groups", "",
              "| group | choices | constants | exceptions | hidden | **total** |", "|---|---|---|---|---|---|"]
    for g, ms in sorted(groups.items(), key=lambda kv: -sum(table[a][k] for a in kv[1] for k in KINDS)):
        row = {k: sum(table[a][k] for a in ms) for k in KINDS}
        lines.append(f"| {g} | {f(row['CHOICE'])} | {f(row['CONSTANT'])} | {f(row['EXCEPTION'])} | "
                     f"{f(row['HIDDEN'])} | **{f(sum(row.values()))}** |")
    text = "\n".join(lines) + "\n"
    open(os.path.join(HERE, 'data', 'tally_free_sixes.md'), 'w').write(text)
    head = open(os.path.join(HERE, 'scripts', 'tally_method_head.md')).read()
    tail = open(os.path.join(HERE, 'scripts', 'tally_method_tail.md')).read()
    open(os.path.join(HERE, 'TALLY_METHOD.md'), 'w').write(head + text + "\n" + tail)
    print(text)


if __name__ == "__main__":
    main()
