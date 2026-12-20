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
* `margin.py`: closed forms of the five right-hand sides g_u(L) (4-periodic in L, exceptions only
  for L ≤ 11) checked vs brute force L ≤ 200; doubling defect
  e_u(N) = Σ_{set bits j<top} Δ²g_u(j+1) + g_u(top) TESTED for every even N ≤ 3000 (g_u := 0 for
  L ≤ 2). Second differences of a 4-periodic function: cancel over 4 doublings.
* PAPER (`PROOF.md`): Lemma 1 (charges: 3 → −1, 5 → +1; a column takes a set of odd tiles iff it
  fits and its charge ≡ L mod 4); Theorem 2 (packing with discard ⇔ 5 inequalities; proof by the
  convex "cheapest exchange first" staircase with slopes −3, −1, −1/3); Theorem 3 (reserve
  R(N) = 4ℓ(N) + 4K + 7 self-sustaining under N → 2N, 2N+2 with boundary cost K).
* `reserve.py`, `chains.py`: maximal reserve cap(N) = 2, 7, 15, 31, 63 at N = 2^10..2^14 (≈ N/260).
  From the max-reserve inventory, all 2^9 digit sequences keep every reserve ≥ 0 for every even
  N0 ∈ [988, 2048] (K = 0); failures only for N0 ≤ 986. (A run with K = 1 was stopped: CPU rule.)
* `sweep_frontier.py`: frontier theorem AND polygon (Minkowski lattice) theorem hold for EVERY
  even N in [8, 8000] (exact DP).
* `create_odd.py` (NEG-type, TESTED): can the arithmetic create odd tiles from 4-tiles? For 3000
  random zero-sum quads in E(1024) (types (2,2), (4,0), (0,4)), the 8 children NEVER split into a
  zero-sum 3-set + zero-sum 5-set (0/3000). Reason (PAPER): a zero-sum signed triple of children
  Σ s_i(2x_i + e_i d_i) = 0 forces |Σ s_i x_i| ≤ 3, i.e. an almost-zero-sum triple among the
  parents; for a quad x + y = z + w the triple sums are ±w, ±(2x − w), … which are small only in
  degenerate cases. So within the split framework odd tiles are conserved (doubled), not created:
  the reserve must come from the base design.
* sweep extended: also N = 8002 + 98k ≤ 20000 (123 values): no failure (frontier and polygon).

## 2026-12-20 — round 2 (orchestrator: close H's discard gap; exact layer (C))

* Read SYNTHESIS_1 §1, §8, h/REVIEW_ROUND2.md §1, d/RULES_T.md.
* **Theorem E (PAPER, `exact.py` TESTED 300 random multisets + frame heights, 0 differences):**
  exact packing ⇔ clock settings zᵢ ≡ Lᵢ (4), −L/3 ≤ z ≤ L/5, Σz = q − p, Σ|z| ≤ p + q,
  #{L ≢ 5z mod 8} ≤ r. Proof: per column w ∈ [|z|, w_max] in steps of 2 (neutral pairs 3+5).
  No cited theorem; the 2-D problem becomes 1-D. {3333},{5555} are clock switches, not surplus.
* Corollary W (explicit window; `window_check.py` TESTED N = 2048..12000, 0 outside the exact
  set); flex ≈ N/207, switch pools ≈ N/1100 (`window.py`, N = 2^10..2^20).
* `corrections.py`: per digit correction with copied settings z, z → z−1, z+1 (clock identity);
  drift ±4 only at heights 5, 6, 9, 10 and settings ±3; cost ≤ 2.
* Frame height changes per generation: |Δ| ≤ 3·popcount + 4 entries, total height change ≤ 2
  (every even N ≤ 20000, both transitions).
* **Theorem R (PAPER, crude constants a = 24, b = 4K + 40).** `sim_exact.py` (charge copy +
  greedy switches + Theorem E check), K = 12: random δ, 100 chains × 10 generations: failures
  62/4/0/0 at N₀ = 2^11..2^14 (balanced base); constant extreme δ (`adversarial.py`): N₀ = 2^13
  fails for δp = δq = ±12, N₀ = 2^14, 2^15 never fail. Threshold ≈ 2^14 under worst-case K.
* Class n ≡ 1: intermediate generations carried with one virtual cell on column 1 (tiled = cells
  + 1); terminal: column p shortened by 3, gadget tile removed (O(1), Theorem E directly).
