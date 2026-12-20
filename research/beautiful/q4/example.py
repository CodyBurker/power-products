"""print a solution of q4rule.py column by column (markdown table): cells, exponent+side, charges"""
import sys
import importlib
mod = importlib.import_module(sys.argv[2] if len(sys.argv) > 2 else "q4rule")
build, verify = mod.build, mod.verify

n = int(sys.argv[1])
lhs, rhs, info = build(n)
assert verify(n, lhs, rhs, big=True)
side = {a: (b, +1) for a, b in lhs}
side.update({a: (b, -1) for a, b in rhs})
def odd(x):
    while x % 2 == 0:
        x //= 2
    return x
cols = {}
for a in side:
    r = odd(a)
    cols.setdefault(r, []).append(a)
# B-columns: 3c belongs to root c
B = {c for c in range(3, n // 2 + 1, 2) if 3 * c in side and 4 * c in side and 8 * c not in side}
for c in B:
    cols[c] = [c, 2 * c, 3 * c, 4 * c]
    if 3 * c in cols and 3 * c != c:
        cols[3 * c] = [x for x in cols[3 * c] if x != 3 * c]
        if not cols[3 * c]:
            del cols[3 * c]
print(info)
print("| column | cells | exponent (side) | charge of 2 | charge of 3 |")
print("|---|---|---|---|---|")
for r in sorted(cols):
    cells = sorted(cols[r])
    v2 = sum(side[a][1] * side[a][0] * ((a & -a).bit_length() - 1) for a in cells)
    v3 = sum(side[a][1] * side[a][0] for a in cells if a // r == 3)
    s = ", ".join(f"{side[a][0]}{'+' if side[a][1] > 0 else '−'}" for a in cells)
    print(f"| {r if r > 1 else 'tray'} | {', '.join(map(str, cells))} | {s} | {v2:+d} | {v3:+d} |")
