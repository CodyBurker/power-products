"""Agent F round 2: value sets of D for the AP quad {x, x+3d | x+d, x+2d} over all orders,
and the ladder lemma check."""
import itertools
def Dvals(x, d):
    el = [(x, 1), (x+3*d, 1), (x+d, -1), (x+2*d, -1)]
    out = {}
    for perm in itertools.permutations(range(4)):
        D = sum(p * el[i][1] * el[i][0] for p, i in enumerate(perm))
        out[perm] = D
    return out
a = Dvals(101, 2); b = Dvals(357, 2)
indep = {p: a[p] for p in a if a[p] == b[p]}
print("orders with D independent of x (d=2):", {p: v for p, v in indep.items()})
print("value set:", sorted(set(indep.values())))
# which side patterns: position -> sign
for p, v in indep.items():
    signs = ['+' if q in (0, 1) else '-' for q in p]
    print(p, ''.join(signs), v)
