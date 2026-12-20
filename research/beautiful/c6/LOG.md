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
