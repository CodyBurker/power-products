# CANDIDATE_STEERED — Free Sixes with a steered slide (Agent D6)

A small modification of the verified Free Sixes rules, aimed only at the small-n layer (the
large-n proof is unchanged). Status: **TESTED** (exact sweep n = 3..4095, no search, evaluated by
the hypotheses of the LEAN frame theorem `solution_of_inventory_unsorted` incl. the greedy
hypothesis; the generic closure `scripts/gen.py` reproduces the Lean lists at all 3993 n where
`Position6` holds, 0 mismatches). Not in Lean.

## The two rules

The Lean layout has one linear degree of freedom, the slide **h** (the C-run's b′ block starts
at τ + 2 + 2h). Lean takes h ∈ {0, 1} (it turns out h = [n mod 8 ∈ {0,1,2,3}], TESTED to 20000).
Replacing h by h + 2j moves 2j triples between the fold run (a) and the slide run (c) and keeps
c + h, κ = 4(c + h + ι), |W| and every parity unchanged (TESTED), while
slack(r23) − 8j and slack(r4) + 8j: **their sum Σ is invariant** (`INEQUALITIES.md` §3).

* **hk (steer the fold length):** if R4 < 0, take the least j < 0 with R4 ≥ 0; if R23 starts
  above x0, the least j > 0 that repairs it. (One sentence: *the fold run is shortened or
  lengthened by whole pairs of triples until both free runs around it are non-negative.*)
* **sq23 (the square goes where the odd run is):** with the square (n ≡ 1 mod 4), exactly one of
  R1, R23 has odd length, and slide (h) decides which. If no odd square lies in R1, flip h
  (R23 becomes the odd run) and put the hole at the largest odd square in R23 (`sqwin`: even if
  it meets the window cells x0 − 1..x0 + 5).

## Result (`data/rules_*.txt`, n = 3..4095)

| rules | failures | largest | failures > 63 |
|---|---|---|---|
| Lean Free Sixes | 104 | 437 | 47 |
| + hk | 84 | 437 | 32 (all sq) |
| + sq23 | 76 | 265 | — |
| + sq23 + hk | 55 | 265 | 73, 77, 265 |
| **+ sq23 + hk + sqwin** | **54** | **265** | **73, 265** |

Exceptional n with both rules: all n ≤ 63 except 36, 39, 52, 54, 55, 58, 59, 61, 62; and 73
(bank of < 2 coins after the moves), 265 (with the Lean h the square 225 lies below R1; with h
flipped the only odd square in R23 = [311, 439] is 361 = x0 + 3, a cell of the window quad, and
R4 = [489, 527] holds none). For n ≥ 438 the rules are the Lean rules (no
modification fires).

Negative result: "centre the fold run" (a := nearest integer to n/12 of the right parity, which
would make r4's slack independent of the counts) fails at n = 289, 297, 361, 441, 445, 729,
2025, 2601, …: moving h down shortens R1 by 2j and pushes the square n = p² out of it
(`data/rules_center_3_4095.txt`). The square and the fold length pull h in opposite directions.

## Comparison with Free Sixes (adjustment 6 §3)

* **Concepts eliminated:** none. **Introduced:** none new — slide (h) becomes an integer
  parameter instead of a bit; the square is allowed in R23 as well as R1 (the hole/hole-pair
  mechanism is already generic).
* **Exceptions:** the class of failures "square below R1" (33 values up to 437) and "fold run too
  long" (26 values up to 122, mostly n ≡ 2 mod 8) disappear except n = 73, 265.
* **Choices:** two extra rule lines (j for hk; flip + p for sq23). h was already a choice.
* **Hidden bookkeeping:** none added to the large-n proof (the rules coincide for n ≥ 438). A
  Lean version would need h : ℤ (or h and a second shift) in `Params`, and the hole in R23 in
  `r23Pieces` (a hole and the window in the same run: four piece patterns instead of three).
* **Capacity inequalities:** none new; r23 and r4 merge into Σ ≥ 0 (with 8-granularity).
* **Finite certificates:** a uniform statement "works for all n ≥ 266" (TESTED to 4095; ≥ 4096 is
  the Lean theorem) — certificates or kernel checks would be needed for 3 ≤ n ≤ 265 only
  (54 genuine exceptions, the rest by evaluation), versus 3 ≤ n ≤ 4095 now.
* **Smallest faithful example:** unchanged (n = 39 is not affected).
* **Pedagogy:** "the slide is the one knob; it moves pairs of triples between the two families"
  is easy to show; the square "goes where the odd run is" removes the arithmetic coincidence
  "is there an odd square in the top sixth below n?".
* **Lean status:** not formalized (the rule change touches `Slide/Layout.lean` definitions).
* **Where complexity moved:** from a list of 104 certificates to a two-line rule and a
  four-pattern `r23Pieces`.
* **Discovery story:** the viewer who sees the n = 437 failure ("no square fits in R1") asks
  "why must the square be in R1?" — answer: because R1 is the run made odd by slide (h); flipping
  h makes R23 odd instead, and R23 is three times longer.
