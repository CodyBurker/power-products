"""B6: print the complete accounting of one n in a mode of build_pf.py: every column with its
tiles (signed exponents bottom to top), side and torque; then the inventory by role."""
import sys
from build import torque, verify
from build_pf import build

n, mode = int(sys.argv[1]), sys.argv[2]
lhs, rhs, info = build(n, mode)
assert verify(n, lhs, rhs, big=True)
print(f"n = {n}, mode {mode}: F = {info['F']} (old {info['Fold']}, pairs {info['Fpair']}), H = {info['H']} "
      f"(old {info['Hold']}, pairs {info['Hpair']}), a = {info['a']}, c = {info['c']}, h = {info['h']}")
print("free O-runs after fold/slide/fixed:", info['free_O'], " free V-runs:", info['free_V'])
print("blocks:", info['blocks'], " re-cuts:", info['recut'], " left-over O-dominoes:", info['left2'],
      " V-quads:", info['v_quads'], " bank:", info['bank'], " tiles in the greedy:", info['greedy_tiles'],
      " switched:", info['switched'], " greedy residual:", info['residual'])
bycol = {}
for it in info['items']:
    bycol.setdefault(it['col'], []).append(it)
tot = 0
for k in sorted(bycol):
    parts = []
    for it in sorted(bycol[k], key=lambda it: it['pos']):
        d = it['side'] * torque(it['tile'])
        tot += d
        tag = it['kind'] + ('*' if it.get('paired') else '')
        parts.append(f"{tag}[{' '.join(('+' if s * it['side'] > 0 else '-') + str(e) for e, s in it['tile'])}] D={d}")
    print(f"  column {k:3d}: " + "  ".join(parts))
print("total torque:", tot, "  exact check: OK")
