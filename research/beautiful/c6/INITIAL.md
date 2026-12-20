# C6 — INITIAL report (Agent C: uniform counting and exception handling)

Branch `exp/adj6-c-uniform`, directory `research/beautiful/c6/`. Written 2026-12-20, independent
of the other adjustment-6 agents. Status words: **LEAN** (kernel-checked, axioms ⊆ {propext,
Classical.choice, Quot.sound}), **CAND** (paper argument), **TESTED** (computation, evidence in §6).

**Addendum (05:15 UTC, same day).** A stronger candidate grew out of §3: **FREE COLUMN** —
column 1 needs no zero sums, so it takes whatever is left over ("pair up; the odd one out goes to
column 1"). It removes, besides the items of §1, the bit h, the window quad and all parity lemmas;
no n mod 8 remains. For d = −1 its gadget is the plain square **(p²)^n = p^(2n)** (the hole is
harmless there). TESTED end to end: every n ≥ 150 up to 8000 (baseline 438) and 280 of 280 sampled
n up to 65540. See
`CANDIDATE_FREE_COLUMN.md`; the design of §3 is kept as `CANDIDATE_UNIFORM_GADGETS.md`. Lemma R of
§2 is now **LEAN** in full (`lean/C6Rigid.lean`).

N = 2n. Frame = the verified frame (bases = cells of columns of height ≥ 3). d := #frame cells − n.

## 1. Result in five lines

1. **The count pattern is rigid, and the two signs are of different nature.** d = b₁ − b₀ (the two
   lowest binary digits of n). If every odd column is balanced on its own, the bases lie in the
   frame (CAND, §2); so for d = 0 the base set is *forced*, for d = +1 exactly one frame cell is an
   exponent, and for d = −1 there is no such solution: **for n ≡ 1 (mod 4) every solution of the
   puzzle has a base outside the frame (LEAN, `exists_base_off_frame`)** — a multiplicative
   identity between two columns (the second power law, (p²)^e = p^(2e)) is unavoidable. A surplus is
   repaired additively, a deficit only multiplicatively: no single identity does both (§5).
2. **The hole is an artifact.** New deficit gadget, the **coin square**:
   (p²)^e · 2^(e+2) = p^(e−2) · (2p)^(e+2) (LEAN, `coinSquare_valid`), with e = p² ± 4. The four
   numbers p², e − 2, e, e + 2 are four consecutive odd numbers = two whole dominoes of the run.
   No hole, no hole pair, no element of V, no separate choice of e, no ε-shift of the layout.
3. **The split n ≡ 2 / 6 (mod 8) and the number 1 as an exponent are artifacts.** New surplus
   gadget, the **2-triple**: the number 2 becomes an exponent and joins *any* domino,
   x + 2 = (x + 2) (LEAN, `twoTriple_ssum`). It works in both subclasses; the cell 1 is always a base.
4. **The table "which exponent is loose, by n mod 8" is an artifact of presentation.** One rule,
   the **shed law**: of the two top runs (top of track O, top of track V) exactly one is odd; its
   top member is z, on the cell 1 (TESTED for all eight classes, old and new gadgets; CAND proof by
   one count, §4; parity principle LEAN, `even_odd_count_of_ssum_zero`).
5. **End to end** (TESTED, §6): Free Sixes with the three changes (coin square, 2-triple, shed law),
   no search, exact check against the original statement: **0 failures for 438 ≤ n ≤ 8000**; below
   438 it works for 337 values of n (baseline 329). The layout formulas become class-free:
   c = the largest even number ≤ |S| − m′, a = m′ − c, with m′ = m − [d = +1]; no ε, no ι, no n mod 8.

## 2. Rigidity of the frame (what is necessary)

**Lemma R (CAND; half of it LEAN).** Let a solution be *column-balanced*: for every odd m ≥ 3 the
signed exponents of the bases with odd part m sum to 0. Then every base lies in the frame.

*Proof.* Let x be a base with odd part m. If m = 1, x is a power of two and is in the frame. If
m ≥ 3, column m contains a base, so its signed sum has a nonzero term; a sum of one positive number
is not 0, and two different positive numbers do not cancel; so column m holds ≥ 3 bases, hence
4m ≤ N. ∎

Consequences (#bases = n in any solution; the frame has n + d cells — LEAN `card_bases_mod4`):

* d = 0 (n ≡ 0, 3 mod 4): in a column-balanced solution **the bases are exactly the frame**. The
  rule "a column is used in full or not at all" (a [CHOICE] in N's Move 3, with a MISSING
  motivation) is forced; column boundaries are **not adjustable**.
* d = +1 (n ≡ 2 mod 4): exactly one frame cell is an exponent; it is a cell of column 1 or a cell
  of a column of height ≥ 4.
* d = −1 (n ≡ 1 mod 4): impossible. Unconditionally (count alone): **every solution has a base
  whose odd part exceeds N/4** — LEAN: `exists_base_off_frame (n) (hn : n % 4 = 1) (s : Solution n) :
  ∃ pr ∈ s.lhs ++ s.rhs, pr.1 ∈ frameExps (2 * n)`. Its column has ≤ 2 cells, so it is unbalanced,
  and every prime of its odd part needs a second unbalanced column: the smallest such pattern is
  {p, p²}, i.e. the square. Exhaustive check (TESTED): all 2 solutions for n = 5 and all 83 995 for
  n = 9 have columns 3 and 9 unbalanced.

Exhaustive small cases (TESTED, `scripts/exhaust.py`, all solutions up to exchange of sides):
n = 3: 2, n = 4: 4, n = 5: 2, n = 6: 118, n = 7: 375, n = 8: 5 582, n = 9: 83 995. Column-balanced
ones: n = 6: 12 of 118, **and in all 12 the frame cell that is an exponent is the number 2**;
n = 8: 236 of 5 582 (bases = the frame, as Lemma R says); n = 7: none (too small).

## 3. The three changes

### 3.1 Coin square (d = −1)

Deficit: an exponent must become a base. By §2 it has to be through an identity across columns;
the simplest is x = p², cancelled inside column p: (p²)^e against p-cells whose exponents sum to
2e. The baseline uses one cell (p^(2e)): 2e is an element of V, e an element of S, both taken at
block boundaries (ε-shifts), and p² leaves a hole. **Use two cells instead: 2e = (e − 2) + (e + 2).**

    (p²)^e · 2^(e+2) = p^(e−2) · (2p)^(e+2)            [LEAN: coinSquare_valid]

Exponents e − 2, e, e + 2: three consecutive odd numbers. Take them next to p²: the run that
contains p² is cut into dominoes; take the domino of p² and the next domino on the side of p²'s
partner. Then e = p² ± 4 (the nearer member of the next domino). One rule; nothing remains of the
hole. The piece occupies p², p, 2p (column p starts two levels higher); its 2-adic excess is
−(e + 2), so it goes on the scale with the triples (flip = exchange the sides).

Smallest examples (TESTED, exact): n = 81: 81^77 against 9^75 · 18^79, and 1^161;
n = 85: 81^85 against 9^83 · 18^87, and 1^138.

### 3.2 2-triple (d = +1)

Surplus: one frame cell must become an exponent (§2). Candidates in column 1: 1 (baseline, n ≡ 2
mod 8: 1 + (N−2) = N−1), 2^t (baseline, n ≡ 6 mod 8, on the cell 1), **2** (with any O-domino:
x + 2 = (x+2)), 4 (with any pair of difference 4). The first two are tied to one parity class each
(1 is odd, so it needs |O| odd; 2^t sits on the cell 1, so nothing may be shed, so |O| even). The
number 2 is even and lives in a zero-sum triple with a domino, so it is indifferent to the class:

    {x, 2 ‖ x + 2},   D = ±(x − 2)                        [LEAN: twoTriple_ssum, twoTriple_D]

Rule used: x + 2 = the top free member of track O after z has been shed. It serves as one of the
m triples (m′ = m − 1). Column 1 is tiled from the cell 4 upwards. Smallest example (TESTED):
n = 62: 17^117 against 34^2 · 68^115, and 1^106.

### 3.3 Shed law (all classes)

z := the top member of the one top run (R4 on track O, W on track V) that is odd. In the baseline
it reproduces the table (n ≡ 1, 4, 7: N − 1; n ≡ 0, 3, 5: top of W; n ≡ 2: both tops, with 1;
n ≡ 6: none). With the two new gadgets *exactly one* is odd in every class.

## 4. Why exactly one top run is odd (CAND)

All runs other than the two top runs are even by the one bit h (|R1| = c + 2h and
|R23| = σ − |S| + a − c − h − 1 have the parity of |S| + m′ + h). The free exponents must fill
2F + 6H + 4Q cells (pairs of the fives, sixes, quads), the cell 1, and the gadget takes an even
number of them (coin square: 4 including p²; 2-triple: 2). So the number of free exponents is odd,
so an odd number of runs is odd, so exactly one of the two top runs is. The "count" used here is
the board count (cells = exponents), the same fact Lean now uses in `w_par`; the table by n mod 8
disappears from the definition of z and from the proof for R4.

## 5. Table: exception → necessary / artifact

| item of the baseline | verdict | under which assumptions | proof / counterexample |
|---|---|---|---|
| pattern d = 0, −1, +1, 0 | **necessary** | column-balanced solutions | Lemma R: bases ⊆ frame (LEAN, `bases_in_frame_of_columnBalanced`); count LEAN |
| "columns in full or not at all" | **forced** for d = 0 | column-balanced | LEAN, `bases_eq_frame_of_columnBalanced` |
| adjustable column boundaries | **impossible** | column-balanced | Lemma R (LEAN); n ≡ 1 (4): `not_columnBalanced_of_mod4_eq_one` (LEAN) |
| a square-type identity, n ≡ 1 (4) | **necessary** | none (every solution) | `exists_base_off_frame` (LEAN); smallest pattern {p, p²} (CAND); n = 5, 9 exhaustive (TESTED) |
| one identity for both signs | **impossible** | column frame | deficit needs an unbalanced column (LEAN/CAND), surplus is met inside balanced columns |
| the hole in a run | **artifact** (two ways) | — | removed by the coin square (identity LEAN; end to end TESTED); or made harmless by FREE COLUMN, where the plain (p²)^n = p^(2n) works (TESTED) |
| the hole pair (n ≡ 1 mod 8) | **artifact** | — | same |
| choice of e; use of 2e ∈ V; ε-shifts | **artifact** | — | same |
| position of p² (threshold 438) | **partly necessary** | any repair by a square | squares cannot be steered: "some free run contains an odd square with room" stays. Artifact: the restriction to R1 (the coin square needs no label of S; any free run of track O will do) |
| split n ≡ 2 / n ≡ 6 (mod 8) | **artifact** of the gadgets 1 and 2^t | — | 2-triple (identity LEAN; end to end TESTED). With 1 or 2^t the split *is* forced by the parity of \|O\| |
| the number 1 as an exponent | **artifact** | — | same; exhaustive n = 6: all 12 column-balanced solutions use the exponent 2 |
| 1^(2^t) | **artifact** | — | same |
| a loose exponent on the cell 1 | **necessary** for n ≡ 4, 7 (8) | all cells but 1 in zero-sum tiles | \|O\| is odd and a zero-sum tile has evenly many odd exponents (LEAN parity principle); elsewhere a uniform choice |
| which z, table by n mod 8 | **artifact** of presentation | — | shed law (TESTED; CAND §4) |
| "exactly one loose exponent, on the cell 1" | **artifact** | — | FREE COLUMN: column 1 takes any number of leftovers, one per cell (TESTED every n ≥ 150 to 8000; `crumbPiece_valid`, `solution_of_inventory_offset` LEAN) |
| the bit h, the window quad and its two forms, ε/ι shifts, parity lemmas | **artifact** of the previous row | — | same: they exist only to make every run even |
| the classes n mod 8 | **artifact**; only d = b₁ − b₀ (n mod 4) is real | column frame | same, with rows 1 and 4 |

## 6. Evidence records

**E1 (new design end to end).** Implementation `scripts/build_c.py` (N's `build.py` plus three
switches), commit c76ab0d (sha256 366a6ee11c2f8033…). Command
`build_c.py 438 8000 --free6 --coin --shed --two`. Parameters: Free Sixes; coin square with
p = largest odd, p² ≤ n; 2-triple at the top of track O; z by the shed law. Search / fallback: none
(a violated rule raises `Fail`). Verification: `verify` (permutation of 1..2n; equality prime by
prime). Failures: 0 of 7563. Completion line: `range 438..8000: 7563 ok, 0 failures`
(`data/sweep_new_438_8000.txt`). Range 3..437: 337 ok, 98 failures, last 437 (baseline: 329 ok,
106 failures, last 437); the failures above 122 are all n ≡ 1 (mod 4) with no odd square in R1 —
the same cause as in the baseline.

**E2 (shed law reproduces the table).** `build_c.py 3 1000 --free6 --shed`: 892 ok, 106 failures,
identical to the table version (the rule raises `Fail` if the number of odd top runs is not the
expected one).

**E3 (exhaustive small n).** `scripts/exhaust.py n`, n = 3..9, complete enumeration by depth-first
search with exact prime-by-prime pruning; outputs `data/exhaust_*.txt`, each ends with `COMPLETED n`.

**L1 (Lean).** `lean/C6Gadgets.lean`, checked with `lake env lean` in the audit tree (LN built):
`coinSquare_valid`, `coinSquare_excess`, `twoTriple_ssum`, `twoTriple_D`, `ssum_emod_two`,
`even_odd_count_of_ssum_zero`, `exists_base_off_frame`; axioms ⊆ {propext, Classical.choice,
Quot.sound}; no sorry.

## 7. Negative results and obstructions

* **C-O1.** No boundary adjustment and no other choice of roles removes the discrepancy inside the
  column frame (Lemma R). Any design with d ≡ 0 must balance odd primes across columns.
* **C-O2.** A deficit gadget with a steerable position does not exist among the simple ones: the
  promoted exponent x must have all its primes in other unbalanced columns; x prime forces
  {x, 2x, 3x} with a 3-adic debt; x = qr needs two pairs with equal sums (five exponents, a hole);
  x = p³ or 3^k lands anywhere. Squares are the densest family, and the coin form is hole-free.
* **C-O3.** A coin containing p² in an inner position cannot pay for it (2e = f + g has no solution
  among the other three members); p² must be an end of its coin: hence the rule "partner's side".
* **C-O4.** The coin square has odd excess (e ± 2 on the cell 2p): in class d = −1 the parity of the
  total torque changes; the existing change of order of one triple absorbs it (TESTED), it does not
  disappear.
* **C-O5.** 1^(2^t) and 1 + (N−2) = N−1 cannot be made uniform (parity of |O|), top cells 8u of
  tall columns can (8u = (4u−1) + (4u+1)) but depend on the alignment of R1 mod 4. The number 2
  (or 4) is the class-free choice.

## 8. Next

1. `CANDIDATE_UNIFORM_GADGETS.md` with the comparison list of adjustment 6 §3 and N's tally.
2. Lemma R in Lean (column-balanced ⇒ bases ⊆ frame; corollary: no column-balanced solution for
   n ≡ 1 mod 4).
3. Use the freedom of the coin square (any free run) to lower the threshold of the class
   n ≡ 1 (mod 4); look at the window quad with the new gadgets.
