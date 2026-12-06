# The one-dimensional absorber (E5)

Labels: LEAN (Absorber1D.lean, axioms propext / Classical.choice / Quot.sound), PAPER, TESTED, CONJ.

## 0. Summary

* The absorber needed by a 1-D (binary, prime 2 only) design is a classical lemma on signed sums
  of a complete sequence: **LEAN**, about 150 lines, plus about 150 lines that turn it into a
  `Solution n` for 2-adic items and for binary-design column groups.
* In a binary design the absorber needs no dedicated construction. The L = 3 triples are
  ≈ N/16 coins of 4 (sum ≈ N/4). Two reserved 4-blocks give the coins 1 and 2, and the second
  is also a parity switch. The hypotheses are then (B) every other group has a placement with
  |defect| ≤ 4K₃ + 4 ≈ N/4, and (P) ∏ a^b over all pairs is a perfect square (a parity bit).
* "One-dimensional" forces the binary design. A gadget whose 3-, 5- and 7-defects vanish for
  every exponent square lives on a binary tile k{1, 2^a, 2^b, 2^{a+b}} (§5). In 7-smooth designs
  the leftover X of odd-count tile types keeps the defect 4-dimensional.
* `absorber_dirs` (LEAN) is the multi-dimensional version. It applies whenever each absorbing
  item moves along *one* fixed direction. It fits E3's twin quad design over {2, 3} (§6).

## 1. M3's absorber, precisely (master, `research/m3_proof.md` §2.5–2.6)

* **Defect space** Z⁴ (exponents of 2, 3, 5, 7). A gadget is a 7-smooth tile τ times a rough k,
  carrying an exponent square (e, p, q). Its defect is ±(p·u_τ + q·v_τ), where the sign is the
  side flip.
* **What must be cancelled:**
  (i) X, which is one gadget for each of the ≤ 45 non-AB types with odd count, plus 2 star
  gadgets, each carrying a filler block (P, Q) ∈ {(1,2), (2,1)}. The total R is bounded by the
  target table (310, 221, 105, 93), a finite check over the 45 types.
  (ii) The T twinless squares (T ≈ 150–200), whose e1 coefficient q can be as large as
  NEED ≈ 0.9A.
  (iii) The ladder squares, the 3 flip blocks and the surplus twins.
* **Resources:** the AB gadgets (tiles {1,2,3,6}, {4,5,8,10}, {7,9,14,18}), ≥ Φ(A/6) + Φ(A/10) +
  Φ(A/18) − 6 of them. Each sends q to e1 and p ≤ 10 to its family's second direction
  (e2, d5 or d7).
* **Conditions:**
  - (T) #AB ≥ nsq + 3 + T;
  - (Tg) T_b ≤ S_b;
  - (O) 11 ladder ones per family;
  - the exceptional coefficient x* ∈ [11, 20];
  - four parity flips f1–f4;
  - completeness of e1 up to NEED, which is why the ladder (core 1, 2, 4, 4, 12×6, 84×J and
    nested rungs) exists.
* **Structure:** this is already four 1-D complete-sequence problems (`Complete.exists_signs`
  on master). The weight comes from coupling (one gadget feeds two coordinates), from X (the
  target table, the star pair), and from the large e1 coefficients (the ladder).
* **Not absorber-related:** the windows and the patch (`WindowsTargets.lean` §W). They come from
  gap pairing of the exponent set E into squares. The binary analogue is E1's repair window.

## 2. The lemma (PAPER; LEAN `complete_reach`, `absorber`, `absorber_zero`)

**Definitions.** A list c₁, …, c_k of naturals is *complete* if c_i ≤ 1 + Σ_{j<i} c_j for all
i. A signed sum is Σ ±c_i.

**Lemma A.** If c is complete with sum S, every t ∈ Z with |t| ≤ S and t ≡ S (mod 2) is a
signed sum of c.

*Proof.* Induction on k; take t ≥ 0, the case t < 0 being symmetric. Write t = t′ + c_k. Then
t′ ≤ S − c_k. If t′ < −(S − c_k), then c_k > S − c_k + t ≥ S − c_k, so c_k = S − c_k + 1 and
t = 0. But then t − S = −(2(S − c_k) + 1) is odd, which is impossible. The parity condition
passes to t′. ∎

**Lemma B (absorber).** Let the coins C be complete and let the further terms D satisfy
d ≤ ΣC + 1 for each d ∈ D. Then D ++ C reaches every t with |t| ≤ ΣC + ΣD and
t ≡ ΣC + ΣD (mod 2). *Proof:* appending terms ≤ ΣC + 1 keeps completeness; apply Lemma A. ∎

**The hypotheses are necessary in general.** Every signed sum is ≡ Σ (mod 2). For coins {1} and
D = {3} the reachable values are ±2 and ±4, not 0.

**Coin bank** (`complete_coins_124`): [1, 2, 4, …, 4] is complete with sum 4k + 3.

## 3. Products (LEAN `solution_of_items2`, `even_sizes_iff`)

A *2-adic item* (lhs, rhs, dl, dr) is valid if prodPow lhs·2^dl = prodPow rhs·2^dr. Flipping
swaps the sides. Its size is |dl − dr|. Suppose the items are valid, use 1..2n exactly once, and
their sizes are C ++ D (in any order) as in Lemma B with target 0. Then some choice of flips is
a solution. The parity of Σ sizes equals the parity of Σ dl + Σ dr whatever the flips are.

## 4. The binary design (LEAN `binary_absorber`, `binary_absorber_124`; PAPER/TESTED below)

Bases are written k·2^i. A *group* is a set of entries of one column with equal exponent sums on
both sides (Z), or any entries of column 1. Its defect is Σ i·f over its entries, with f the
signed exponent. Every group is a 2-adic item (`colItem_valid`), and flipping a group keeps (Z).

**Theorem (PAPER from LEAN).** Suppose a (Z)-design is grouped as above, and:

* **(C)** there is one group of size 1, one of size 2, and K₃ groups of size 4;
* **(B)** every other group has size ≤ 4K₃ + 4;
* **(P)** Σ v₂(a)·b over all pairs is even, that is, ∏ a^b is a perfect square.

Then flipping groups achieves (D), and the design is a solution.

**Coins.**

* An L = 3 triple (a, −(a+b), b) on positions 0, 1, 2 has defect ±(b − a), which is 4 under
  E1's rule R4. There are K₃ = #{odd k ∈ (N/8, N/4]} ≈ N/16 of them.
* A 4-block (square x, x+p, x+q, x+p+q) on 4 consecutive positions has defect depending on x
  unless + sits on {0,3} and − on {1,2}, or the reverse. The x-independent sizes are
  {2p+q, p+2q, |q−2p|, 2q−p} (TESTED for p < q < 120, `sq_defect.py`).
  - (1,3)-square {x, x+1, x+3, x+4} with x ≡ 2 (mod 4) and all four entries > N/2: coin 1
    (`sq13_coin1`).
  - (1,4)-square {x, x+1, x+4, x+5} with x ≡ 1 (mod 4) and all four entries > N/2: coin 2, or 7
    (`sq14_coin2`, `sq14_coin7`), so it is also the parity switch. The coin list {1, 2, 4, …} or
    {1, 4, …, 7, …} is complete either way.
* Under these congruences all entries are odd or ≡ 2 (mod 4) and > N/2, so they are legitimate
  binary-design exponents.

**(B) for E1's families.**

| family | smallest \|defect\| over placements | status |
|---|---|---|
| L = 3 triple (R4) | 4 | PAPER |
| 4-block of nearby dominoes, q − p ≤ 40 | ≤ 32 (generally \|q − 2p\|, and 0 for the GP–AP gadget) | TESTED |
| double 5-gadget | 0 | TESTED, 300 random instances at N = 2000 and 20000 |
| 6-group {x, x+4, w+4 \| x+2, x+6, w} with w ≈ x | ≈ x ≥ N/4: **fails** | PAPER (N4) + TESTED |
| 6-group with w ≈ x/2, 2x/3, 3x/2 or 2x | ≤ 6 | TESTED |
| E1 designs: columns L = 5, 7, ≥ 8 | almost all 0 | TESTED, n = 1000, 2000 |

**Obstruction N4 (PAPER).** Take 2m signed values, all of absolute value in [x, x+δ], on 2m
consecutive positions. The defect is x·(Σ₊pos − Σ₋pos) + O(m²δ), and
Σ₊pos − Σ₋pos = 2Σ₊pos − m(2m−1) is odd when m is odd. So |defect| ≥ x − O(m²δ). Hence 6-groups
of comparable values are never small, and E1's L = 6 columns violate (B): TESTED, 0 of 15 and
0 of 32 columns reach 0, with maximum 0.63N and 0.65N. The fix is to choose w ≈ 3x/2 (x ≤ 2N/3)
or w ≈ 2x.

**Column 1** must not be left as single entries: their sizes i·e reach ≈ 11N (TESTED). Treat it
as a long column whose position 0 (base 1) is a free cell, and fill it with GP–AP 4-blocks (defect
0), pairs (2^{a+1}, u) | (2^a, ·) with small defect, or the coin squares above.

## 5. Why one-dimensional means binary, and what the absorber removes

* The defect of a square gadget on tile (0, a, b, a+b) is ±(p·b′ + q·a′) with a′ = t₂ − t₁ and
  b′ = t₃ − t₁. It lies on the 2-axis for every (p, q) iff t₂/t₁ and t₃/t₁ are powers of 2, which
  means a binary tile. Such gadgets are the binary design's 4-blocks; E3's T3 and E1's R3 give
  the density limits.
* **Hybrid** (7-smooth tiles with twin cancellation, binary tiles as absorbers): the leftover X
  of the 45 non-AB types still has 3-, 5- and 7-defects. A 1-D absorber cannot cancel them
  unless every non-binary type count is made even, which is not available in M3's layout.
  Twinless squares on binary tiles have sizes ≈ q up to NEED, so a ladder would still be needed.
  **Dead end** for M3.

**What the 1-D absorber removes, relative to M3:**

| M3 item | 1-D (binary) replacement |
|---|---|
| ladder: core, nested rungs, D̄/nsq bounds (Ladder.lean, 435 lines) | none: the L = 3 triples are a free coin bank of sum ≈ N/4 |
| target table (310, 221, 105, 93) over 45 types, star extraction | none: there is one coordinate, and X does not exist |
| 3 AB families, coupling e1 ↔ (e2, d5, d7), x*, (O), (Tg) | none: each group has one size |
| 4 parity flips | 1 switch, the (1,4)-square |
| Lemma Z (LemmaZM3.lean, 761 lines) | `binary_absorber` (Absorber1D.lean, about 300 lines including the product plumbing) |
| windows and patch (gap-pairing leftovers) | **not removed**; the analogue is E1's repair window |

**What it costs:** 8 reserved exponents (two squares) and two 4-slots in long columns; the bound
(B) on the tiling families; condition (P).

## 6. Several directions (LEAN `absorber_dirs`) and E3's twin quad design

Let V be an abelian group. If item i contributes ±c_i·w_{j(i)} for directions w_j, and each
direction separately satisfies the hypotheses of Lemma B with target coefficient t_j, then
Σ_j t_j·w_j is reachable.

For E3 (primes 2 and 3), PAPER/CONJ:

* An unpaired twin unit on a non-parallelogram quad contributes ±12s·w_Q, so it is a
  single-direction item. For example, the quad {1, 2, 3, 12} has w = (1, 0).
* Fine coins come from class 1: (4, u) | (2, 2u∓1) is (±1, 0); (9, u) | (3, 2u±1) is (0, ±1);
  (8, u) | (2, 3u−2) is (2, 0). Here u ≡ ±1 (mod 6).
* Each coordinate needs its own parity condition and its own switch. Octet swaps change the
  defect by even amounts only.
* Main risk: class-1 singletons with arbitrary exponents have size up to N log N. Pair them with
  zero defect, (x, 2u) | (x², u), or arrange class 1 as a long column.
