# Agent B, round 2 — the EXACT packing layer (no discard) and the exact reserve theorem

Answers Agent H's gap (h/REVIEW_ROUND2.md §1.3): in the frame every exponent sits on a cell, so
nothing may be discarded and "dissolving" surplus odd tiles is not available. Below: an exact,
self-contained packing theorem (no cited lattice-polygon theorem), an explicit window for the true
heights, and an exact reserve theorem for Agent D's recursion. Labels as in RULES.md.

Notation. Heights L₁, …, L_k ≥ 3 (for the frame: H(N) = heights of the columns k ≥ 3 plus column 1
above its cell 1 as an ordinary column of height t = ⌊log₂ N⌋). Inventory: p threes, r fours,
q fives with 3p + 4r + 5q = ΣL. Write W = p + q (odd tiles) and Z = q − p (net charge).
Charge of a tile = size − 4. In one column with a threes, b fours, c fives put
w = a + c, z = c − a; then a + b + c = (L − z)/4 and 3a + 5c = 4w + z.

## 1. Theorem E (exact packing) — PAPER; TESTED

**Theorem E.** The inventory (p, r, q) fills the columns exactly iff one can give every column a
charge zᵢ with
  (i) zᵢ ≡ Lᵢ (mod 4) and −Lᵢ/3 ≤ zᵢ ≤ Lᵢ/5 (the charge is realizable in that column),
  (ii) Σ zᵢ = q − p,
  (iii) Σ |zᵢ| ≤ p + q,
  (iv) #{i : Lᵢ ≢ 5zᵢ (mod 8)} ≤ r.

*Proof.* One column, charge z ≡ L (mod 4): its fillings are the (w, z) with w ≡ z (mod 2),
w ≥ |z| (a, c ≥ 0) and 4w + z ≤ L (b ≥ 0). So w ranges over the numbers ≡ z (mod 2) in
[|z|, w_max], where w_max = h or h − 1 with h = (L − z)/4, according as h ≡ z or not
(mod 2); h − z = (L − 5z)/4, so w_max = h − [L ≢ 5z (mod 8)]. The range is non-empty iff (i).
The column's number of fours is b = h − w ≥ [L ≢ 5z (mod 8)].
(⇒) Read off zᵢ, wᵢ from a packing: Σzᵢ = Z, Σ|zᵢ| ≤ Σwᵢ = W, and r = Σbᵢ ≥ #{L ≢ 5z}.
(⇐) Σ|zᵢ| ≤ W ≤ Σ w_max,i: the upper bound is (iv), because Σ hᵢ = (ΣL − Z)/4 = W + r. All
three numbers have the parity of Z (W ≡ Z since W − Z = 2p). Each wᵢ can be raised from |zᵢ| to
w_max,i in steps of 2, so some choice has Σwᵢ = W. Put aᵢ = (wᵢ − zᵢ)/2, cᵢ = (wᵢ + zᵢ)/2,
bᵢ = hᵢ − wᵢ: then Σa = p, Σc = q, Σb = r. ∎

TESTED (`exact.py`): equals the exact DP feasible set on 300 random multisets (heights 3..30,
1–8 columns) and on the frame heights H(N) (with column 1) and M(N) (without) for
N ∈ {256, 512, 1000, 1024, 1500, 2048}: 0 differences.

**What the theorem says in pictures.** A column is a 4-hour clock: choose its setting z (net
charge, ≡ L mod 4). The setting costs |z| odd tiles (all 3s if z < 0, all 5s if z > 0). Any further
odd tiles in the column come as **neutral pairs 3 + 5 replacing 4 + 4** (w rises by 2 at fixed z).
A column needs at least one 4 iff its height and setting do not match mod 8 (L ≢ 5z).
So the 2-dimensional packing problem is a 1-dimensional problem: choose the clock settings.
(H's packs {3,3,3,3} and {5,5,5,5} are not surplus: they are clock switches z → z ∓ 4.)

**Corollary S (exact staircase).** If (p, q) satisfies the five inequalities of Theorem 2
(PROOF.md) and the congruence, and z_t is the charge vector of the staircase point
(P_t, Q_t) ≤ (p, q) of that proof, then (p, r, q) packs exactly iff additionally
r ≥ #{i : Lᵢ ≢ 5z_{t,i} (mod 8)}. (Theorem E with z = z_t; (iii) is P_t + Q_t ≤ p + q.)
This replaces discarding: the surplus (p − P_t, q − Q_t) is placed as neutral pairs, never
dissolved.

## 2. The explicit window for the true heights — PAPER + TESTED

Canonical packing at N: every column takes its cheapest clock setting (0 for L ≡ 0; +1 for L ≡ 1;
−1 for L ≡ 3; for L ≡ 2 half the columns −2, half +2; with `--bal`, also the other two-option
classes split half/half). Let Z*, A* = Σ|z|, m* = #{L ≢ 5z} be its totals,
flex = (ΣL − Z*)/4 − A* − m* (the number of extra odd tiles it can absorb as 3+5 pairs), and
U = the smaller of the numbers of columns that can switch their setting by +4, resp. −4
(switches: 5 ↔ 333, 55 ↔ 33, 3 ↔ 555, ∅ ↔ 3333 / 5555; each switch changes Σ|z| by ≤ 4 and
the four-count by ≤ 1).

**Corollary W (window).** For every u ≤ U, every inventory with
  |(q − p) − Z*| ≤ 4u, (q − p) ≡ Z* (mod 4), and A* + 4u ≤ p + q ≤ A* + flex − 2u
packs exactly. (Proof: u switches, then Theorem E; (iv) uses r = (ΣL − Z)/4 − W.)

TESTED (`window_check.py`): every window point lies in the exact DP set for N = 2048, 4096,
6000, 8192, 12000 (0 outside; the window is about 40% of the whole feasible set).
Sizes for the frame heights (`window.py`): canonical point p* ≈ 0.0856 N, q* ≈ 0.0179 N;
**flex ≈ N/207** (e.g. 80 at 2^14, 316 at 2^16, 5028 at 2^20); U ≈ N/1100 (13 at 2^14,
52 at 2^16). Answer to "how many columns hold ≥ 2 fours": that is exactly what flex counts
(each 3+5 pair needs two 4s of one column); ≈ N/410 pairs.

## 3. Theorem R (exact reserve along the recursion) — PAPER (with explicit, crude constants); TESTED

Let a *state* at N be an exact packing of the frame heights H(N), described by its clock settings
z, together with the supply (p, q). Its **margins**: λ = W − Σ|z| (spare odd tiles, as pairs),
ρ = r − #{L ≢ 5z} (spare fours), σ₊, σ₋ = numbers of columns switchable by +4, −4.
By Theorem E a state is a packing iff Σz = Z, λ ≥ 0, ρ ≥ 0.

**Step (charge copy).** For N' ∈ {2N, 2N + 2}: (1) each column k has the two children 2k ± 1;
copy its setting to both. (2) The heights change by the digit corrections Δ = H(N') − 2H(N)
(TESTED for every even N ≤ 20000: Δ has at most 3·popcount(N) + 4 entries, the total height
changes by at most 2). For a correction (j+1, j+1) → (j, j+2) give the settings z − 1, z + 1:
the clock identity (z − 1) + (z + 1) = 2z, mirroring j + (j + 2) = 2(j + 1), keeps the charge
total; where z ± 1 is not realizable (heights 5, 6, 9, 10 and settings ±3; `corrections.py`)
the best replacement drifts the total by exactly ±4; every correction costs ≤ 2 in Σ|z| and ≤ 2
in the four-count. (3) The arithmetic supplies (2p + δp, 2q + δq), |δp|, |δq| ≤ K (Agent D:
K = 12), with the right total. (4) The charge mismatch D = (q' − p') − Σz is ≡ 0 (mod 4) (both
sides ≡ ΣL'), |D| ≤ 4|Δ| + 2K; remove it with |D|/4 switches.

**Theorem R.** Each margin x ∈ {λ, ρ, σ₊, σ₋} satisfies x' ≥ 2x − (a·ℓ(N) + b) with
ℓ = number of binary digits and absolute constants; crude accounting gives a = 24, b = 4K + 40.
(Each of the ≤ 3ℓ + 4 entries of Δ changes Σz and Σ|z| by ≤ 4 and the four-count and the pools
by ≤ 1. There are ≤ (4|Δ| + 2K)/4 ≤ 3ℓ + 4 + K/2 switches, each costing ≤ 4 in λ and ≤ 1 in ρ,
σ±. The supply changes W by ≤ 2K and r by ≤ (2 + 8K)/4.) Hence if all four margins are
≥ a·ℓ(N₀) + a + b at N₀, they stay ≥ a·ℓ(N) + a + b at every descendant
(x' ≥ 2aℓ + 2a + 2b − aℓ − b = a(ℓ+1) + a + b). By Theorem E there is then an exact packing at
every generation, for both transitions and every class.

*Proof.* Steps (1)–(4) are explicit; Theorem E certifies exactness; the margin bounds are the
cost accounting just listed; the induction is one line. ∎ The relative errors are summable
(x/N converges), as in Theorem 3.

TESTED (`sim_exact.py`, `adversarial.py`; the procedure of the proof, greedy switches):
- K = 12, random δ each generation, random digit choices, 100 chains × 10 generations:
  from the balanced canonical base, failures 62 / 4 / 0 / 0 for N₀ = 2^11, 2^12, 2^13, 2^14
  (min margin seen at 2^14: 21).
- K = 12 with constant extreme δ = (±12, ±12) every generation, 40 chains × 10 generations:
  N₀ = 2^13 fails when δp = δq (ρ resp. λ drain by 24 per generation, more than the base
  margin 20 regenerates); **N₀ = 2^14 and 2^15: 0 failures in all four sign patterns**
  (min margins 20 and 48).
So the honest threshold for the packing layer under Agent D's worst-case K = 12 is
N₀ ≈ 2^14 (n₀ ≈ 8192), with base margins λ, ρ ≈ 40, σ± ≈ 13. With D's actual (structured) δ
it is presumably lower; the paper constants are far worse (aℓ + a + b ≈ 470 at ℓ = 15, K = 12).

## 4. What the packing layer assumes (interface, including class n ≡ 1)

1. In every generation the tiled exponents have total size = total height of the frame board.
   Classes n ≡ 0, 3: {1, z} untiled; n ≡ 2: nothing untiled. Then the frame heights H(N) are
   the board.
2. **Class n ≡ 1 inside the recursion** (D's pre-gadget object, Free = {1, z₁, z₂}): there is one
   more tiled exponent than base cells. The packing layer carries this generation on a board with
   **one virtual cell on top of column 1** (height t + 1). Nothing is placed for real at such a
   generation; the state only has to survive the next step, whose board is real again (the copy
   step only reads heights). `sim_exact.py` uses exactly this board for N ≡ 2 (mod 8).
3. **Class n ≡ 1 as the target** (D's terminal lemma, open): the gadget tile a + 2e = b + c sits
   on three fixed cells at the bottom of column p (e on the cell p²). The packing layer then
   needs the board H(N) with column p shortened by 3 and no virtual cell, and the inventory
   without the gadget tile. For N ≥ 2^8 the remaining height L_p − 3 ≥ 3 (L_p ≥ ⌊log₂√N⌋ + 1).
   This is an O(1) change of heights and inventory, covered by any margin ≥ 6: Theorem E
   applies directly. If the gadget tile is not a 4-element tile on 3 cells but something else,
   only these O(1) numbers change.
4. The supply doubles up to |δp|, |δq| ≤ K per generation (D: K = 12), and a base window
   [N₀, 2N₀ + 2] whose inventories lie in Corollary W's window with margins ≥ the tested values
   (≈ 40, 40, 13, 13 at N₀ = 2^14).
5. Nothing else: no layouts, no memory of where a tile was, no dissolution, no arithmetic about
   which tiles can be re-cut.

## 5. Layer (C) for the manuscript (one page)

**Lemma (clock).** Give a tile of size s the charge s − 4 (3 ↦ −1, 4 ↦ 0, 5 ↦ +1). In a column of
height L filled with tiles, the charges add up to L − 4·(number of tiles) ≡ L (mod 4).

**Theorem (packing).** Columns of heights L_i ≥ 3 can be filled exactly with p threes, r fours and
q fives (3p + 4r + 5q = ΣL) iff the columns can be given clock settings z_i ≡ L_i (mod 4),
−L_i/3 ≤ z_i ≤ L_i/5, with
  Σ z_i = q − p,  Σ |z_i| ≤ p + q,  #{i : L_i ≢ 5 z_i (mod 8)} ≤ r.

*Proof.* In a column with setting z, the odd tiles are |z| of one kind (3s if z < 0, 5s if z > 0)
plus some neutral pairs 3 + 5. Each pair replaces two 4s, so the number w of odd tiles runs over
|z|, |z| + 2, … up to the number of tiles h = (L − z)/4, or h − 1 when h and z have different
parity, i.e. when L ≢ 5z (mod 8), and then the column keeps a 4. Summing over the columns, the
total W = p + q can be any number of the right parity between Σ|z_i| and Σh_i − #{L ≢ 5z}
= (W + r) − #{L ≢ 5z}. ∎

**Which settings to choose (the staircase).** Short columns have no choice (heights 3, 5, 6, 7,
11 force 3, 5, 3+3, 3, 3). A column ≡ 1, 2, 3 (mod 4) chooses between two settings
(5 or 333; 55 or 33; 3 or 555). Switching them cheapest first traces a convex staircase with
slopes −3, −1, −1/3 in the (threes, fives)-plane. The region above it is cut out by five
inequalities: p ≥ f₃, q ≥ f₅, p + q ≥ n₁ + 2n₂ + n₃, 3p + q ≥ n₁ + 2n₂ + 3n₃ + 4n₆,
p + 3q ≥ 3n₁ + 2n₂ + n₃. Spare odd tiles go in as 3 + 5 pairs.

**Doubling.** Every column has two children of the same height, except one pair per binary digit
of N, whose heights j+1, j+1 become j, j+2. Copy the settings. For a split pair, z, z become
z − 1, z + 1, the clock version of j + (j + 2) = 2(j + 1). Everything doubles, the digits cost
O(log N), and a margin of order log N renews itself: spare pairs, spare 4s and switchable columns
all double each generation.

(Precise constants, tested thresholds and the class n ≡ 1 conventions: §§2–4 above.)
