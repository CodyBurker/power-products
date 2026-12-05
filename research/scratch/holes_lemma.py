"""Lemma H (interval with sparse holes) — explicit construction + random test.

Lemma H.  Let I = [lo, hi] and H a set of holes in I with lo + 3 <= h <= hi - 3 for h in H and
h' - h >= 7 for consecutive holes.  If |I \\ H| = 0 (mod 4) and #odd(I \\ H) is even, then I \\ H is a
union of disjoint additive squares {x, x+p, x+q, x+p+q}.

Construction (left to right).  Let c be the number of not yet used elements of the current segment
below the hole h, mod 4 (all earlier ones are cut into blocks {x, x+1, x+2, x+3}).
  c = 0: nothing;
  c = 2: square {h-2, h-1, h+1, h+2};
  c = 1: straddle pair (h-1, h+1) (difference 2);
  c = 3: square {h-3, h-2, h+2, h+3} and straddle pair (h-1, h+1).
The next segment starts after the elements used above h.  The last segment has length = 0 mod 4.
All straddle pairs have difference 2; two of them, (h-1, h+1) and (h'-1, h'+1), form the square
{h-1, h+1, h'-1, h'+1}.  Their number s is even:  every block and every local square above has
exactly 2 odd elements, a straddle pair (h-1, h+1) has 2 odd elements iff h is even, so
    #odd(I \\ H) = 2 (|I \\ H| - 2 s) / 4 + 2 e    (e = #straddle pairs with h even),
hence s = |I \\ H| / 2 - #odd(I \\ H) + 2 e = 0 (mod 2).                                  QED
Usage: python3 research/scratch/holes_lemma.py   (random test)
"""


def interval_with_holes(lo, hi, H):
    """Squares (x, p, q) partitioning [lo, hi] minus H, by the construction of Lemma H."""
    H = sorted(H)
    sq, straddle = [], []
    start = lo
    for h in H:
        c = (h - start) % 4
        for x in range(start, h - c, 4):
            sq.append((x, 1, 2))
        if c == 2:
            sq.append((h - 2, 1, 3))
        elif c == 1:
            straddle.append(h - 1)
        elif c == 3:
            sq.append((h - 3, 1, 5))
            straddle.append(h - 1)
        start = h + 1 + c
    assert (hi + 1 - start) % 4 == 0, "count of I \\ H is not 0 mod 4"
    for x in range(start, hi + 1, 4):
        sq.append((x, 1, 2))
    assert len(straddle) % 2 == 0, "odd number of straddle pairs (#odd(I \\ H) odd?)"
    for a, b in zip(straddle[0::2], straddle[1::2]):
        sq.append((a, 2, b - a))
    return sq


if __name__ == '__main__':
    import random
    rng = random.Random(7)
    done = 0
    while done < 20000:
        lo = rng.randrange(0, 50)
        hi = lo + rng.randrange(30, 400)
        k = rng.randrange(0, 12)
        H = set()
        for _ in range(200):
            if len(H) == k:
                break
            h = rng.randrange(lo + 3, hi - 2)
            if all(abs(h - g) >= 7 for g in H):
                H.add(h)
        rest = [x for x in range(lo, hi + 1) if x not in H]
        if len(rest) % 4 or sum(x % 2 for x in rest) % 2:
            continue
        sq = interval_with_holes(lo, hi, H)
        got = sorted(x + i * p + j * q for x, p, q in sq for i in (0, 1) for j in (0, 1))
        assert got == rest, (lo, hi, sorted(H))
        assert all(p >= 1 and q >= 1 and p != q for x, p, q in sq)
        done += 1
    print("Lemma H construction verified on", done, "random instances")
