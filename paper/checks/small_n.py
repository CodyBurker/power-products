"""Independent plain-Python check of explicit solutions for 3 <= n <= 4095 (untrusted aid; the
proof of record is the Lean kernel check, see Section 7 of the paper).

Sources: n = 3..40 are parsed from the Lean certificate files (`PowerProducts.lean`,
`PowerProducts/Certificates/N*.lean`, and `Stored/*.lean` where present); n = 41..4095 are read from `data/cube_solutions/`
(gzipped JSON with fields n, lhs, rhs).  For each n it checks that the pairs use 1..2n exactly
once and that every prime occurs to the same power on both sides.  These stored solutions need
not be literally the ones in the Lean certificates for n >= 1001 (those use compact encodings).
Usage: python3 small_n.py [LO HI]   (run from paper/checks)
"""
import glob, gzip, json, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
LO, HI = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (3, 4095)
spf = list(range(2 * HI + 1))
for i in range(2, int((2 * HI) ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, 2 * HI + 1, i):
            if spf[j] == j:
                spf[j] = i


def ok(n, lhs, rhs):
    nums = sorted([x for p in lhs + rhs for x in p])
    if nums != list(range(1, 2 * n + 1)):
        return False
    bal = {}
    for side, ps in ((1, lhs), (-1, rhs)):
        for a, b in ps:
            while a > 1:
                q = spf[a]
                bal[q] = bal.get(q, 0) + side * b
                a //= q
    return all(v == 0 for v in bal.values())


sols = {}
pat = re.compile(r"certified_n_(\d+)\s*:.*?lhs := (\[.*?\]),\s*rhs := (\[.*?\]),", re.S)
for f in [os.path.join(ROOT, "PowerProducts.lean")] + glob.glob(os.path.join(ROOT, "PowerProducts/Certificates/N*.lean")):
    for m in pat.finditer(open(f).read()):
        n = int(m.group(1))
        lhs = [tuple(map(int, t)) for t in re.findall(r"\((\d+),\s*(\d+)\)", m.group(2))]
        rhs = [tuple(map(int, t)) for t in re.findall(r"\((\d+),\s*(\d+)\)", m.group(3))]
        sols[n] = (lhs, rhs)
pat2 = re.compile(r"storedLhs_n_(\d+) : List \(ℕ × ℕ\) :=\s*(\[.*?\])\s*noncomputable def storedRhs_n_\d+ : List \(ℕ × ℕ\) :=\s*(\[.*?\])", re.S)
stored = {}
for f in glob.glob(os.path.join(ROOT, "PowerProducts/Certificates/Stored/*.lean")):
    for m in pat2.finditer(open(f).read()):
        stored[int(m.group(1))] = tuple([tuple(map(int, t)) for t in re.findall(r"\((\d+),\s*(\d+)\)", m.group(k))]
                                        for k in (2, 3))
for n in range(max(LO, 41), HI + 1):
    f = os.path.join(ROOT, "data/cube_solutions/n%05d.json.gz" % n)
    if not os.path.exists(f) and n in stored:
        sols[n] = stored[n]
    elif os.path.exists(f):
        d = json.load(gzip.open(f))
        sols[n] = ([tuple(p) for p in d["lhs"]], [tuple(p) for p in d["rhs"]])
missing = [n for n in range(LO, HI + 1) if n not in sols]
bad = [n for n in range(LO, HI + 1) if n in sols and not ok(n, *sols[n])]
print(f"small_n.py {LO}..{HI}: {HI - LO + 1 - len(missing)} solutions checked, "
      f"{len(bad)} invalid {bad[:10]}, {len(missing)} missing {missing[:10]}")
