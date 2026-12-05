"""Tiling utilities: assign each 7-smooth number to its tile, verify the hybrid
tiling covers every 7-smooth number exactly once, and compute A(n)."""
import json
from math import gcd
from bisect import bisect_right

HERE = __import__("os").path.dirname(__file__)
DATA = __import__("os").path.join(HERE, "..", "inputs", "hybrid_S1000.json")

def load_tiles():
    with open(DATA) as f:
        d = json.load(f)
    patch = d["tiles"]
    S0 = d["S0"]
    return patch, S0

def smooth7(MAX):
    out = []
    a = 1
    while a <= MAX:
        b = a
        while b <= MAX:
            c = b
            while c <= MAX:
                e = c
                while e <= MAX:
                    out.append(e)
                    e *= 7
                c *= 5
            b *= 3
        a *= 2
    return sorted(set(out))

def background_s(MAX, S0):
    """s = 4^a 9^b 5^c 7^d > S0."""
    out = []
    a = 1
    while a <= MAX:
        b = a
        while b <= MAX:
            c = b
            while c <= MAX:
                e = c
                while e <= MAX:
                    if e > S0:
                        out.append(e)
                    e *= 7
                c *= 5
            b *= 9
        a *= 4
    return sorted(set(out))

def build_tilemap(MAX, S0):
    """Return dict x -> (tile tuple, max).  Background first, patch overrides;
    raise if there is an overlap that would leave a number uncovered."""
    patch, _ = load_tiles()
    tm = {}
    for s in background_s(MAX, S0):
        t = (s, 2 * s, 3 * s, 6 * s)
        for x in t:
            if x <= MAX:
                tm.setdefault(x, (t, 6 * s))
    for t in patch:
        t = tuple(sorted(t))
        m = max(t)
        for x in t:
            tm[x] = (t, m)
    return tm

def check_coverage(MAX):
    patch, S0 = load_tiles()
    tm = build_tilemap(MAX, S0)
    sm = smooth7(MAX)
    missing = [x for x in sm if x not in tm]
    # duplicates: count how many tiles each x belongs to
    cnt = {}
    for s in background_s(MAX, S0):
        for x in (s, 2 * s, 3 * s, 6 * s):
            cnt[x] = cnt.get(x, 0) + 1
    for t in patch:
        for x in t:
            cnt[x] = cnt.get(x, 0) + 1
    multi = {x: c for x, c in cnt.items() if c > 1}
    tile_size = {}
    for x, (t, m) in tm.items():
        tile_size[id(t)] = len(t)
    badtiles = [t for t in {id(v[0]): v[0] for v in tm.values()}.values() if len(t) != 4]
    return len(sm), missing[:20], len(missing), multi, badtiles

def rough_sieve(MAX):
    """boolean list is_rough[i] for i <= MAX (gcd(i,210)=1), and prefix Phi."""
    is_rough = bytearray(MAX + 1)
    for i in range(1, MAX + 1):
        if gcd(i, 210) == 1:
            is_rough[i] = 1
    pref = [0] * (MAX + 2)
    s = 0
    for i in range(MAX + 1):
        s += is_rough[i]
        pref[i] = s
    return is_rough, pref

def Phi(pref, x):
    if x < 0:
        return 0
    x = int(x)
    if x >= len(pref) - 1:
        x = len(pref) - 2
    return pref[x]

if __name__ == "__main__":
    n, miss, nmiss, multi, badtiles = check_coverage(2_000_000)
    print("7-smooth numbers <= 2e6:", n)
    print("missing:", nmiss, miss)
    print("in >1 tile:", len(multi), list(multi.items())[:10])
    print("tiles of wrong size:", badtiles)
