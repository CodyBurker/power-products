"""Checks the worked example of Section 2 (n = 12) exactly.  Usage: python3 example12.py"""
right = [(5, 9), (20, 14), (6, 17), (12, 19), (2, 11), (4, 13), (8, 18)]
left = [(10, 23), (3, 15), (24, 21), (16, 22), (1, 7)]
used = sorted([x for p in right + left for x in p])
assert used == list(range(1, 25)), used
P = lambda ps: __import__("math").prod(a ** b for a, b in ps)
assert P(right) == P(left)
print("n = 12 example: 1..24 used once, products equal:", P(right) == P(left))
print("common value = 2^%d * 3^%d * 5^%d" % (
    sum(b * ((a & -a).bit_length() - 1) for a, b in right),
    sum(b for a, b in right if a % 3 == 0), sum(b for a, b in right if a % 5 == 0)))
