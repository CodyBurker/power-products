# C6 — LOG (Agent C, adjustment 6: uniform counting and exception handling)

Branch `exp/adj6-c-uniform`, directory `research/beautiful/c6/`. Status words: LEAN / CAND / TESTED.

## 2026-12-20 04:40 UTC — start

Read MISSION_ADJUSTMENT_6, ADJ6_BRIEF, N's ONE_PAGE §1, §2, §7, PATH_FREE_SIXES moves 3–5, 15, 16,
N's `build.py` (copied to `scripts/build_n.py`, unchanged).

First thoughts (paper, before any computation):

1. d := #bases − n = b1 − b0, the two lowest binary digits of n (n = …b1 b0). [CAND, trivial]
2. Rigidity: if every odd column m ≥ 3 is balanced on its own (signed exponents sum to 0), then every
   base lies in a column with ≥ 3 bases, so #bases ≤ #frame cells = n + d. Hence
   d = 0: the base set is FORCED to be the frame; d = +1: exactly one frame cell is an exponent;
   d = −1: impossible, so for n ≡ 1 (mod 4) EVERY solution has a base of odd part > N/4 and an
   unbalanced column: a cross-column identity is unavoidable (unconditionally: by count alone the
   frame has only n − 1 cells). [CAND → Lean target]
3. Idea "the square eats a coin": (p²)^e · 2^(e+2) = p^(e−2) · (2p)^(e+2); the three exponents are
   consecutive odd numbers next to p², so p² and they are two whole dominoes of the run: no hole,
   no hole pair, no element of V, no separate choice of e, no ε-shifts in the layout. To test.

## 04:45–05:00 UTC — three changes, all TESTED end to end; identities LEAN

* `scripts/build_c.py` = N's builder + switches `--coin` (coin square), `--two` (2-triple),
  `--shed` (shed law), `--top`/pick (which square). Sweeps: 438..8000 with all three: 0 failures
  (`data/sweep_new_438_8000.txt`); 3..437: 337 ok (baseline 329). [TESTED]
* `lean/C6Gadgets.lean`: coinSquare_valid, twoTriple_ssum, parity principle,
  exists_base_off_frame (n ≡ 1 mod 4: every solution has a base outside the frame). [LEAN]
* `scripts/exhaust.py`: all solutions for n ≤ 9 classified (data/exhaust_*.txt). [TESTED]
* Picks of the square in other runs (R23 via p² ≤ 3N/4, …): work, but collide with the window quad
  at isolated n (last 549 for 3/4); R1 pick fails exactly when R1 has no odd square (last 437).
  Not better yet; recorded as open.
* INITIAL.md written.

## 05:00–05:10 UTC — Lemma R in Lean; the PURSE candidate

* `lean/C6Rigid.lean` [LEAN]: `bases_in_frame_of_columnBalanced` (column-balanced ⇒ every base is a
  frame base), `not_columnBalanced_of_mod4_eq_one` (n ≡ 1 mod 4: no column-balanced solution),
  `bases_eq_frame_of_columnBalanced` (n ≡ 0, 3 mod 4: bases = frame). Axioms standard, no sorry.
* `lean/C6Gadgets.lean` [LEAN] extended: `pursePiece_valid` ((2^j)^e alone, excess j·e),
  `coinSquare'` (other side).
* New candidate **PURSE** (`scripts/build_purse.py`): column 1 needs no zero sums, so it takes
  whatever is left over ("pair up; the odd one out goes to column 1"). No n mod 8, no bit h, no
  window quad, no loose-exponent rule, no 1-triple, no 1^(2^t), no hole pair, no parity proofs.
  d = +1: 2^t is a leftover; d = −1: coin square, always upward (p², p²+2, p²+4, p²+6), p² ≤ 3n/2.
  TESTED to 1500: classes n ≢ 1 (mod 4) work for every n ≥ 107; class n ≡ 1 (mod 4) for n ≥ 250
  (pick 3n/2) or ≥ 446 (pick n − 8). Long sweeps to 8000 running.

## 05:10–05:25 UTC — FREE COLUMN candidate complete (TESTED), docs

* Renamed the candidate PURSE → FREE COLUMN (N's "purse" is the bank of coins); script
  `scripts/build_fc.py`; Lean `crumbPiece`.
* `lean/C6Balance.lean` [LEAN]: `balance_blocks_offset` — the frame's balance layer started from a
  fixed offset E (crumbs + square not turned over).
* Sweeps (no search, exact check), files in `data/`:
  - `build_fc.py 3 8000`: 7929 ok, 69 failures, last failure 245; above 106 only n ≡ 1 (mod 4).
  - `--S` (square in the top third of S, p² ≤ n − 8): 84 failures, last 445.
  - `--offset` (fixed offset instead of turning crumbs): 121 failures, last 490.
* Slack of the greedy hypothesis for crumbs: ≥ 4.9 (sample 246..1200, every 37th to 8000).
* `CANDIDATE_FREE_COLUMN.md`, `CANDIDATE_UNIFORM_GADGETS.md` written; INITIAL.md addendum.
* Exhaustive: n = 10 has 1 246 054 solutions, 2192 column-balanced (`data/exhaust_10.txt`).
