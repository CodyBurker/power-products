"""Charge bookkeeping of one digit correction (j+1, j+1) -> (j, j+2) when both copies carry the
same charge z: best replacement charges (z1 at j, z2 at j+2) from the minimal option sets.
Prints, per (L = j+1, z), the replacement, the charge drift dZ = z1 + z2 - 2z, the change of
sum|z| and of the forced-four count m.  'minimal' = charges with |z| <= 3 realizable at L."""
def minimal(L):
    r = L % 4
    base = {0: [0], 1: [1, -3], 2: [-2, 2], 3: [-1, 3]}[r]
    return [z for z in base if -3 * z <= L and 5 * z <= L]
def m(L, z): return 0 if (L - 5 * z) % 8 == 0 else 1
rows = {}
for L in range(4, 60):
    for z in minimal(L):
        best = min(((abs(z1 + z2 - 2 * z), abs(z1) + abs(z2) - 2 * abs(z), z1, z2)
                    for z1 in minimal(L - 1) for z2 in minimal(L + 1)))
        dZ = best[2] + best[3] - 2 * z
        rows[(L, z)] = (best[2], best[3], dZ, best[1], m(L-1, best[2]) + m(L+1, best[3]) - 2 * m(L, z))
        if L < 24 or dZ:
            print("L=%2d z=%+d -> (%+d @%d, %+d @%d)  dZ=%+d  d|z|=%+d  dm=%+d" % (L, z, best[2], L-1, best[3], L+1, dZ, best[1], rows[(L,z)][4]))
print("max |dZ| =", max(abs(v[2]) for v in rows.values()), " max d|z| =", max(v[3] for v in rows.values()),
      " max dm =", max(v[4] for v in rows.values()), " L with dZ != 0:", sorted({L for (L, z), v in rows.items() if v[2]}))
