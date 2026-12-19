# Design L-lite (v2) — Agent G, 2026-12-19

Status: TESTED (`lite.py --v2`, ranges in SUMMARY.md); the proof below is PAPER in outline: identities
and the absorber argument are complete, the chain inequalities are derived asymptotically with
the exact forms asserted literally by `lite.py` (`paper` dict, `--v2` = strict). Nothing is LEAN.

## Statement (one page)

**Setting.** N = 2n. Bases are the x ≤ N with odd part ≤ N/4, arranged in columns k·2^i
(k odd, position i, length L_k). Exponents: E = S ⊔ U with S = odd numbers in (N/4, N/2] =
[σ, τ] and U = {x ∈ (N/2, N] : 4 ∤ x} = V ⊔ B (V = 2S = the x ≡ 2 mod 4, B = the odd ones).
So the exponents form two chains: O = odd numbers in (N/4, N] (step 2) and V (step 4).
Binary reduction (LEAN elsewhere): zero signed sum in every column k ≥ 3 and Σ position · signed
exponent = 0 give equal products.

**Residues.** n ≡ 2 (mod 4): 1 is an exponent (it goes to column 1). n ≡ 1: (p²)^e = p^(2e) with
p the largest odd number with p² ≤ 21N/32 and e = σ + 2a; column p loses its first cell (ε = 1).

**Counts.** Over the columns k ≥ 3 (shortened length for k = p): m = #odd lengths,
F = #lengths ≡ 1, H = #lengths ≡ 2 (mod 4). Then c = |S| − m − ε and a = m − c.

**Atoms** (all zero-sum; a *domino* is a pair (x, x+d) of consecutive free elements of a chain):

| atom | elements | where |
|---|---|---|
| triple, A-run | s + v = b | s_i = σ+2i, v_i = 2σ+4(a−1−i), b_i = s_i+v_i, i < a |
| triple, C-run | s + b = v | s′_j = σ+2a+2ε+2j, b′_j = τ+2+2j, v′_j = s′_j+b′_j, j < c |
| five | {s, v, x+2 \| b+2, x} | A-run slots i < F, with any free odd domino (x, x+2) |
| six | {y+1, y+2, y+6 \| y, y+4, y+5} | the six exponents of the window [y, y+7], y = x₀−1+8j, j < H, x₀ = 2σ+4a+4ε |
| quad | {A, B+d \| A+d, B} | two dominoes of the same chain |

So S is used bottom-up: A-run, e, C-run, and its top c elements are free. Everything not in a
triple, five, six or the gadget is cut, chain by chain, into dominoes inside runs, and
consecutive dominoes are paired into quads; what is left (≤ 13 elements) is *junk*.

**Filling.** A column of length L takes the atom of size 0, 5, 6, 3 for L ≡ 0, 1, 2, 3 (mod 4)
and then quads. Column 1 takes the junk and the surplus quads. (Counting: cells = exponents.)

**2-adic balance.** Each atom on consecutive cells has a size Σ offset · signed value,
independent of where it starts. An odd *block quad* {x, x+6 | x+2, x+4} can be ordered to have
size 0, ±6, ±8 or ±10; K ≥ 2 of them (the *bank*) reach every even number of absolute value
≤ 10K. All other items get a fixed order; orient them greedily, largest first, against the
running total. If the total is odd, first reorder one A-triple from (s, b, v) (size v − s, odd)
to (b, v, s) (size 2s + v, even). The residual is even and ≤ 10K in absolute value as soon as
every item is ≤ 10K + (sum of the smaller items); the bank cancels it.

## Proof obligations (PAPER outline; asserted literally in `lite.py`)

* (S) the S-chain is exact by the choice of c: a + ε + 2c = |S| ⟺ σ+2a+2ε = τ−4c+2.
* (V) V-chain: A (a) | 2e (ε) | sixes (2H) | free | C (c): needs **m + 2H + ε ≤ |S|**.
  Asymptotically m ≈ N/12, H ≈ N/120: N/10 ≤ N/8.
* (O1) τ + 2c + 2 ≤ x₀ − 1, and for ε = 1, τ+2c+2 ≤ p² ≤ x₀−3 (C's b′ below the sixes, p² free).
  Asymptotically the window is [7N/12, 2N/3] ∋ 21N/32.
* (O2) 2a + 8H + 4ε + 1 ≤ σ (sixes below the A-run's b): 0.15N ≤ 0.25N.
* (O3) 4a ≤ N + 1 − 3σ (A-run's b ≤ N − 1): N/6 ≤ N/4.
* (F) F ≤ a and at least F free odd dominoes: N/60 ≤ N/24.
* (J) junk ≤ L₁ − ζ: one single per run (≤ 5 + ε in O, 1 in V), the hole 3σ+4a−2F−2, one
  domino per chain, the exponent 1.
* (Bank) 4c ≤ 10K and L₁·N ≤ 10K + 4c²: the c C-triples (order (s′, v′, b′), size exactly
  b′ − s′ = 4c) bridge from the bank to the largest items (junk cells, size ≤ (L₁−1)N).

Exact counts: |S| = (τ−σ)/2 + 1; m, F, H by Lemma 1 of Design L (odd numbers in dyadic intervals).

## What was removed, relative to Design L v4

| Design L v4 | Lite v2 | why it was not needed |
|---|---|---|
| coin block: coins 1, 2, 4 (12 special elements, x₁) | none | odd block quads already have sizes 0, 6, 8, 10 by order |
| levels 8, 16, 4c, inequalities (K), (K′), (T), Lemma 4 | one greedy + bank | one bridge level (C-triples) suffices |
| block quads, spare dominoes, loose quads (`pairUp`) | dominoes → quads per chain | one rule |
| three chains S, V, B | two chains O, V | S and B are one progression |
| ξ-run of five dominoes (parameter ξ) | fives borrow any free domino | |
| c = ⌊N/32⌋ (free choice) | c = \|S\| − m − ε | S-chain becomes exact, R1 disappears |
| p² ≤ 87N/128, sixes shifted | p² ≤ 21N/32 | |
| threshold n ≥ 4096 (TESTED from 4096) | n ≥ 830 (TESTED from 830) | |
