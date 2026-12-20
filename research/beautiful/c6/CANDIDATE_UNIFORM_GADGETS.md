# CANDIDATE — UNIFORM GADGETS (minimal change to Free Sixes)

Agent C, adjustment 6. A fallback to `CANDIDATE_FREE_COLUMN.md`: it keeps the architecture of
Free Sixes (cell 1 alone outside the tiles, bit h, window quad) and replaces only the three count
gadgets and the table of the loose exponent. Status: identities **LEAN** (`lean/C6Gadgets.lean`),
end to end **TESTED** (E1 of `INITIAL.md`: 438 ≤ n ≤ 8000, 0 failures, no search), rules **CAND**.

## The three changes

| baseline | here |
|---|---|
| n ≡ 1 (4): (p²)^e = p^(2e), e = first odd above the fold's s, 2e ∈ V; hole at p²; hole pair iff n ≡ 1 (8) | **coin square** (p²)^e · 2^(e+2) = p^(e−2) · (2p)^(e+2), e = p² ± 4: the domino of p² and the next domino on the partner's side. No hole, no V, no e to choose, no ε-shift |
| n ≡ 2 (8): 1 + (N−2) = N−1 (1 is an exponent); n ≡ 6 (8): 1^(2^t) | **2-triple** {x, 2 ‖ x+2} with the top domino of track O, in both classes; the cell 1 is always a base |
| z by a table: n ≡ 1, 4, 7: N−1; n ≡ 0, 3, 5: top of W; n ≡ 2: none; n ≡ 6: 2^t | **shed law**: exactly one of the two top runs is odd; its top is z |

Layout formulas become class-free: m′ = m − [d = +1], h = (|S| + m′) mod 2, c = |S| − m′ − h,
a = m′ − c; v′ ends at 2τ; W starts at 2σ + 4a. The class enters only through d ∈ {−1, 0, +1}.

## Comparison with Free Sixes

* **Eliminated:** hole, hole pair, choice of e, the use of 2e ∈ V, ε- and ι-shifts, the group with
  the number 1, 1^(2^t), the table and the residue sets of the loose exponent, the split of
  n ≡ 2 (mod 4) by n mod 8. The cover of R1 is "dominoes minus two consecutive ones" instead of
  two hole cases.
* **Introduced:** the coin square (a piece with torque −(e+2), on the scale); the 2-triple (an
  ordinary triple); the shed law (needs the board count once — as `w_par` does now).
* **Exceptions:** 9 → 6 (coin square; 2-triple; window quad; its two forms; re-cut; change of
  order), counting the shed law as a rule; 9 → 7 if "z is on track O or on track V" is counted as
  a conditional. **Choices** 16 → 15. **Constants** 5 → 3. **Hidden** 12 → 12.
  Total 42 → 36 (or 37).
* **Capacity inequalities:** same nine; "p² ∈ R1" becomes "p² and the next domino ∈ R1".
* **Certificates / range of the rules:** unchanged (every n ≥ 438; 337 instead of 329 values
  below 438).
* **Smallest examples (TESTED):** n = 81: 81^77 against 9^75 · 18^79, 1^161. n = 62: 17^117
  against 34^2 · 68^115, 1^106.
* **Where complexity moved:** the square now has a nonzero odd torque (one more item on the scale;
  the change of order of a triple absorbs the parity); the count of triples from fold and slide is
  m − 1 in both classes with d = +1 (before: only for n ≡ 2 mod 8); the alignment "which side is
  the partner" replaces "is the number below the hole odd" — a parity decides it in both versions,
  but it now selects between two mirror images of one formula instead of adding a piece.
* **Lean cost:** changes in `Slide/Layout.lean` / `Free6/Layout.lean` (Params.e, sq, holeOff,
  r1Pieces, holePairs, θ, z, oneTriple), `Free6/Cover.lean` (R1), `Free6/Parity.lean` (class
  tables → shed law), position `sq`; the frame is untouched (the coin square is a `Piece`; the
  2-triple is a block of `T3`), except that the pieces' total excess is no longer 0
  (`solution_of_inventory_offset`, LEAN, `lean/C6Frame.lean`).

## Discovery story

"One base short: promote an exponent. Only a square can be promoted (LEAN: necessity). Its debt 2e
splits as (e − 2) + (e + 2); put the three next to p² and they are two dominoes." — "One base too
many: demote a cell. Which cell can be an exponent anywhere? The number 2: x + 2 = (x + 2) for
every domino." — "Which exponent is loose? Count: exactly one top run is odd."

## Why FREE COLUMN is preferred

It removes the window quad, the bit h and the parity proofs as well, and makes even the alignment
bit of the coin square disappear (a hole is harmless when odd runs may shed). UNIFORM GADGETS is
the choice if the scale should not carry level-dependent pieces.
