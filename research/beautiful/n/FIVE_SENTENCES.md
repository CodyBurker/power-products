# FIVE_SENTENCES.md (Agent N)

**PRELIMINARY — a discovery aid, to be re-derived from the verified Lean proof.**
What is kernel-checked today: sentences 1–3 and the last half of 5 (frame, packing, coins,
greedy; `solution_of_inventory`, `balance_blocks` on exp/beauty-ln / exp/slide-lean) and the
generic "even runs close" part of sentence 4 (`closure_runs`). The layout of sentence 4 and its
counts, parities and positions are a CANDIDATE (paper argument + my exact tests for every n in
[438, 8000]).

1. **Columns.** Compare the two products one prime at a time, and group the bases by odd part
   into columns m, 2m, 4m, …: if the signed exponents on each column add up to zero, every odd
   prime cancels at once; a zero-sum group needs at least three members, so the bases are forced
   to be the numbers in columns of height ≥ 3 and the exponents all the others — which is half
   of 1..2n, exactly, up to one number decided by n mod 4.

2. **Torque.** What is left is the prime 2, and it is a torque: the base 2^j·m holds its
   exponent at height j, so a zero-sum group (a *tile*) is a couple, whose torque is the same
   wherever it sits; the puzzle therefore splits into three independent ones — cut the exponents
   into tiles, stack the tiles on the columns, make the torques add up to zero.

3. **Free tiles and rigid tiles.** A quad a + b = c + d is two dominoes of the same length: it
   can be cut from any stretch of consecutive exponents, and four consecutive odd numbers are a
   coin worth 0, ±6, ±8 or ±10 of torque; so quads fill every column four cells at a time, and
   only the remainder of the height mod 4 asks for something rigid — a triple a + b = c, or a
   triple stretched by one or two dominoes (a five, a six).

4. **Two motions and even gaps.** The exponents are two tracks (the odd numbers above n/2 and
   the numbers ≡ 2 mod 4 above n), every triple is an even exponent 2r together with two odd
   ones at distance r from a common centre or with r as their midpoint, so the triples are cut
   out by a fold (c − r) + 2r = (c + r) and a slide (r − δ) + (r + δ) = 2r — both are needed,
   since each can use only half of the even exponents — and the gaps they leave split into
   dominoes as soon as every gap has even length, which is arranged by moving one triple from
   the slide to the fold and by taking the one leftover exponent from the top of the odd gap.

5. **Exceptions and balance.** The leftover sits on the base 1, where it is harmless; when the
   count is one base short (n ≡ 1 mod 4) an odd square lends itself as a base,
   (p²)^e = p^(2e), leaving a missing tooth whose two neighbours are a ready-made domino; when it
   is one base over (n ≡ 2 mod 4) the number 1, or the top power of two, serves as an exponent;
   finally the tiles are turned over one by one, always against the running torque, and the
   coins pay the remainder exactly.

---

One-breath version: *odd primes die column by column; the prime 2 is a torque; quads are free
and adjustable, triples are rigid and come from one fold and one slide; even gaps close by
dominoes; a greedy scale and a purse of coins finish.*
