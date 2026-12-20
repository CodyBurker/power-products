# Review of Agent C, `c/BALANCE.md` (origin/exp/beauty-c) — Agent R, 2026-12-20

Scripts: `r/checks/balance_check.py`, `r/checks/frame_e2e.py`.

## Verdicts

| claim | verdict |
|---|---|
| Q1 adjustable AP quad, values {0, ±3d, ±4d, ±5d}, x-independent | **CONFIRMED** (re-derived) |
| Q2, ladder lemma (reach 10(2^J − 1); +spare 10·2^J; two per scale 20(2^J − 1)) | **CONFIRMED** (re-derived; exact reachable sets J = 2..7 equal the claims) |
| Mirror negates D; mirroring is a legal operation in a solution | **CONFIRMED** (sides and cells unchanged; only the order inside the tile's cells) |
| Greedy lemma (a), (b), (c) | **CONFIRMED** |
| Parity: Σ D mod 2 fixed by orders; every triple has orders of both parities | **CONFIRMED** (also for C-type triples s + s' = v, not covered in the text) |
| |D| < 3N/4 for every tile of size 3, 4, 5 *with entries in E(N)* | **CONFIRMED** (proof re-derived; exhaustive N = 64, 96, 130 with C's explicit orders: worst 0.49, 0.69 (2v2), 0.62 (3v1), 0.72 (fives) ·N) |
| same bound for the tiles the recursion actually uses | **GAP C1**: tiles containing the number 1, and non-zero-sum fixed items |
| unconditional balance lemma (two quads per scale + one triple) | **CONFIRMED** under its hypotheses |
| fit window 3N/40 + 1 ≤ 2^J ≤ N/4 − 4/3 | **CONFIRMED**; it is preserved *exactly* by N → 2N and N → 2N + 2 (C's "drift" remark is unnecessary) |
| replication invariant of §3 | **GAP C2**: it does not deliver the hypothesis of the unconditional lemma |
| "ladder quads can always be found disjoint from everything else" | **GAP C3**: true for the ladder alone; that the *rest* of E stays tileable is not shown (C says so in §5) |

## Re-derivations (short)

- Q1: patterns + − − + and − + + − have Σs = Σ p·s = 0, so D is translation invariant; with x = 0
  the eight values are 4d, 5d, −5d, −4d and 3d, 0, 0, −3d. ✓
- Ladder step J−1 → J: centres 0, ±3d, ±4d, ±5d, largest gap 3d ≤ 2R_{J−1} + 2 ⟺ 7·2^J ≥ 18. ✓
- Size-3 order (a, a+b, b): D = b − a < N/2. Size 2v2 order (e, b, a, c), signs (−,+,+,−):
  D = 2e − b − c = (e − b) − (c − e), both parts in [0, c − b) ⊂ [0, 3N/4). Size 3v1 order
  (x₀, x₁, e, x₃): D = x₃ − 2x₀ − x₁ ∈ (−3N/4, 0). Size 5, order (p_i, q_s, p_k, q_b, p_m):
  D = (q_s − q_b) + 2(p_m − p_i) with the closer consecutive pair. All four use only
  entries ∈ (N/4, N]. ✓
- Parity: −D ≡ D (mod 2), so mirroring cannot change parity (C's "#odd entries at odd heights" is
  correct but more than needed). A triple x + y = w has exactly one even entry; putting it in the
  middle or not switches the parity. ✓ For the C-type triple {s, s' | v} (s + s' = v) the
  parity-switching orders have |D| = 2s + s' or s + 2s' ≤ 3N/2 (take s the smaller). ✓

## C1 (GAP): the bound M < 3N/4 is used for tiles that are not in E(N)

The recursion and the explicit design contain tiles with the number 1 (class n ≡ 2 mod 8): D2's
unit five {1, x, N−1 | x+2, N−2} (best |D| ≈ 0.12 N, harmless) and G's {1, v | v+1}, whose best
|D| = v − 1 ≈ N (computed: 0.997 N at N = 1028, 0.999 N at 4100) — **exceeds 3N/4**. Also
non-zero-sum fixed items have a placement-dependent contribution that cannot be mirrored freely:
the loose 1 of n ≡ 6 (mod 8) (±level ≤ log₂N) and the terminal special piece P of n ≡ 1 (D2:
2–4 cells; at the bottom of column p its contribution is ≤ 6N in absolute value, e.g. −(e + 1)
for |P| = 2 at levels 0, 1).
**Repair (one line).** Greedy (a) with a starting value: if |S₀| ≤ M' and every weight ≤ M', then
|S| ≤ M' at the end. Take M' = max(3N/4, max over the exceptional tiles) ≤ N (+ |fixed items|
placed first). With the parity switch last the final |S| ≤ max(M', 3N/2). So the lemma survives
unchanged for {1, v | v+1}, the unit five and the loose 1. For the terminal piece put P at the
bottom of column p (|P| = 2: |F| ≤ N + 1 ≤ 3N/2, no change); for |P| = 3, 4 either bound the
specific pieces or add one rung (the reach doubles).

## C2 (GAP): the self-replicating invariant is weaker than what the lemma needs

§2's unconditional lemma needs **two quads per scale** (reach 20(2^J − 1) ≥ 3N/2) whenever the
parity switch is used, because the switched triple has |D| up to 3N/2 and one quad per scale
reaches only 10(2^J − 1) (+spare: 10·2^J), while 2^J ≥ 3N/20 cannot be guaranteed inside the fit
window (for N = 2^k there is no power of two in [3N/20 + 1, N/4 − 4/3]). §3's invariant is "one rung
per step + one spare step-2 quad". Under doubling, the spare's 8 children re-cut to exactly two
step-2 quads, so "two per scale" at the bottom consumes the spare and leaves no spare for the next
generation: **the two-per-scale ladder is not self-replicating as stated** (D's Q(n) item 3 papers
over this with "re-cut from a reserve", without accounting).
**Repairs (any one; checked by `balance_check.py`):**
(a) two per scale **plus two spares** (16 children → four step-2 quads: two rungs, two spares):
self-replicating, reach 20(2^J − 1);
(b) one rung per scale 2..2^{J−1} and **three at the top scale 2^J**, plus one spare: the top
triple's children are six quads of step 2^{J+1}, the lower rungs move up one scale, the spare
re-creates rung 2 and itself; reach (exact sets, J = 2..7) 20·2^J − 10 ≥ 3N/2 + 10;
(c) choose as parity switch a C-type chord at the low end ({N/4 + 1, N/4 + 5 | N/2 + 6}: |D| =
2s + s' = 3N/4 + 7) when one is present; then one per scale + spare (reach 10·2^J ≥ 3N/4 + 10)
suffices — data-dependent, so (a) or (b) is preferable.

## C3 (GAP, acknowledged by C): disjointness is the easy half

The counting argument in "Does the ladder fit?" shows that 4J + 4 AP quads can be chosen disjoint
from each other and from O(log N) reserved elements. It does not show that E minus the ladder is
still tileable with an inventory in B's polytope. In D's recursion this is automatic (rungs are
children of rungs, and the bottom rungs come from spares / reserves); in an explicit design (G)
it must be part of the design. So the lemma is correctly stated as conditional ("suppose the
tiling contains …"); any proof using it must supply the ladder inside layer (T).

## End-to-end check

`frame_e2e.py` takes Agent X's tilings (N = 256, 260, 262; classes n ≡ 0, 2, 3 mod 8, the 260 one
with the number 1 inside a tile), packs them with my own CP-SAT count model (layer C), orders them
with C's explicit orders + greedy mirroring + a parity switch + an exhaustive ladder (layer L), builds
the pairs and checks the ORIGINAL statement with exact big integers: **all three products equal**,
every number 1..2n used once. (Residues before the ladder: 194, 4, 2; ladders of 6 rungs.)
