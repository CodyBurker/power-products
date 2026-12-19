# Agent B — global tile inventory (branch exp/beauty-b)

Labels: LEAN / PAPER / TESTED (range, script) / CONJ / NEG. Dated entries, newest last.

## 2026-12-19 — round 1

* Read RULES, MISSION §1-5, §7, STATE, elegant-induction LOG; later Agent F FOUNDATIONS.md
  (forwarded by orchestrator): S3/H1, odd transition changes no column, type conservation.
* `columns.py`: H1 (c_L(2N) − 2c_L(N) = b_{L−2} − 2b_{L−1} + b_L, column 1 counted at height
  m+1) TESTED N even in [8, 4096]; M(2N) = M(2N+2) (columns k ≥ 3) TESTED N even ≤ 4096.
* `polygons.py`: hull of D_L (decompositions of a height-L column into 3/4/5, coords
  (a, c) = (#3, #5)). Edge directions are a FIXED finite set = the elementary exchanges:
  3333↔444, 55555... (4·5↔5·4), 35↔44, 334↔55, 333↔45, 3444↔555, 3·5↔5·3.
* `region.py`: exact feasible set F(N) by DP equals the lattice points of the Minkowski sum of
  the column polygons in the coset c − a ≡ S (mod 4) — TESTED N ∈ {64,…,3000} (9 values). (This
  is the 2-D lattice-polygon Minkowski property; no extra congruences.) F(N) is TINY:
  |F| = 1 for N ≤ 256, 2 at 512, 6 at 1024, 22 at 2048, 78 at 4096: the forced short columns
  (heights 3..7) fix almost everything; flexibility ~ N/256 columns of height ≥ 8.
* `dynamics.py`: inventory doubling with discard (odd tiles may be dissolved into 4-tiles):
  from N0 = 512 the chain dies at 4096; from 1000, 1024 it survives 4 doublings with growing
  reachable sets. So a RESERVE is necessary and, once present, grows.
* `frontier.py`: the upward closure of F(N) (what the arithmetic needs, since excess odd tiles
  can be dissolved) is EXACTLY 5 inequalities — TESTED N ∈ {512,1000,1024,2000,2048,3000,4096,6000}.
