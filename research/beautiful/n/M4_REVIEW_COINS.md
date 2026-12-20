# M4_REVIEW_COINS — elegance review of the verified "coins, crumbs, change" proof (Agent N2)

Object reviewed: the proof as verified, `power_products_coins` / `Coins.coins_solutions` on
`exp/fc-lean` @ 9facc66, told move by move in `PATH_COINS.md`; counted in `ADJ6_TALLY.md`.
Where the designer's paper text (`k6/CANDIDATE_COINS.md`) says more or other than the Lean, the
review follows the Lean and says so. This is one reviewer's judgement; no cold review
(`REVIEW_PACKET.md`) has been run on the coins path.

## (a) Meeting it cold: what a curious viewer would not find without being told

Graded F = a viewer would need to be told; D = findable with a hint; derivable steps are not listed.
Move numbers are those of `PATH_COINS.md`.

| # | step | kind | grade | why a viewer would not find it |
|---|---|---|---|---|
| 1 | the square (p²)^σ = p^(2σ) for n ≡ 1 (mod 4), p² the largest odd square below N (Move 7) | exception + 2 choices | **F** | an identity across two columns; nothing before it suggests one. Its *necessity* is a theorem (C, LEAN single file), which helps the story but not the discovery. Why σ (the bottom of both ladders) and why the largest square: told |
| 2 | the shape and place of the fives: a + b + c = d + w, three O-runs directly above the y's, w directly above the triples' w, the d's a run Δ above (Move 11) | 2 choices | **F** | "2 + 2 + 2 = 2 + 4" is natural once said; that it should be three parallel runs packed against the triples, and that the d's then form a run of step 2, is design |
| 3 | the shape and place of the sixes: one V-domino against two O-dominoes 4H apart, below the d's (Move 12) | 2 choices | **F** | "4 = 2 + 2" is natural; the interleaving 4H and the place are not |
| 4 | the balance: sorted greedy, bank of coins with torques 0, ±6, ±8, ±10, crumbs as a one-sided offset, and why it ends at zero (Δ + 20 ≤ 10K, 45N ≤ TΔ, \|D\| ≤ 6N) (Move 19) | 2 constants, 2 choices, 3 hidden | **F** | the told story (notes and change) is not the verified one; the verified one needs three inequalities with constants a viewer cannot guess |
| 5 | the parity switch: the last triple written w, x, y when Σ D + E is odd (Move 19) | exception + choice | **D** | findable once "coins pay even amounts" is said |
| 6 | Δ = 2T rounded up to a multiple of 4, with a lone crumb between x and y when T is odd (Move 10) | choice + hidden case | **D** | "the w must lie on V" gives the multiple of 4 with a hint; the one-member gap surprises |
| 7 | crumbs largest first on the cell 1 (Move 6) | choice | **F** (arbitrary) | any order works for the existence proof; it is a convention that must be stated |
| 8 | the two levels of shedding; left-over O-dominoes of different runs paired into one quad (Move 14) | 2 exceptions + choice | **D** | "pair up, the odd one out to the tray" is findable; that it happens twice, and from the bottom, must be said |
| 9 | the count d ∈ {−1, 0, +1} by n mod 4 (Move 4) | hidden | **D** | the statement is a natural question; its proof is a computation |
| 10 | the head tile of a column by its height mod 4, with a five and a six as single tiles (Move 8) | choice | **D** | as in the baseline |

Not on this list, because a viewer finds them with the previous step in hand: columns, torque,
cut/stack/balance, column 1 is free, one exponent per tray cell, 2^t as a crumb, the slide
"2 + 2 = 4", coins as four consecutive odd numbers, "everything once", stack anyhow.

Compared with Free Sixes, the list lost: the loose-exponent table by n mod 8, the 1-triple and
1^(2^t), the bit h, the hole pair, the window quad in two forms, the re-cut and the order of
service, the second triple family. Those were the steps that made a cold reader give up.

## (b) The work hidden inside lemmas

| item | where | size | remark |
|---|---|---|---|
| count of bases, four cases of n mod 4 | `card_bases_mod4`, `card_frame` | 160 lines (inherited) | |
| board count and "column 1's rest ≡ 0 (mod 4)" | `board_count`, `use_one_mod4` | one statement for all d and every number of crumbs | genuinely uniform: no residue class |
| column statistics T, F, H | `Coins/Count.lean` | 369 lines (a copy of LC's Lemma C3) | |
| room of the columns and the tray: heights ≥ 3, column p, crumbs ≤ 10 < t − 2 | `Room`, `room_of_le`, `length_crumbsOf_le` | | the frame wants **three spare tray cells**: this excludes n = 39 (tray full) by my hand evaluation |
| square window and its place above the d's | `Position.sq`, I2; `ksq`, `k_room_sq` | | |
| **room inequalities** I1, I2, I3, T ≥ 1 | `Position`; D's `KRoom` | 167 + 206 lines | **I1 is tight** (slack ≈ N/127; baseline N/40): one slide spends 6T + 4F ≈ 0.467 N of V's N/2. D proves all for n ≥ 1024 |
| capacity of the scale Δ + 20 ≤ 10K | `Capacity.change`, `length_bank_ge` | | the equal-torque triples are the small items of the greedy |
| crumb offset 45N ≤ T·Δ | `Capacity.offset`, `torque_le_of_le_ten` | | needs n large: the T·Δ ≈ 2N²/225 against 45N |
| \|D\| ≤ 6N for five tile forms | `hM` with `*_abs` | | |
| cover | `Coins/Cover.lean` + `FC/Shed.lean` | 380 + 363 lines | no hole cases, no window forms, no parity hypothesis |
| **small cases** | `PowerProductsCoins.lean`, `Certs/` | **4093 certificates, 294 MB** | the paper rules work from 181 (K, TESTED), the Lean layout gives exact solutions from 399 and passes every frame hypothesis from 463 (TESTED); the certificates are *not* produced by this construction. The causes of the gap 181 → 463: the crumbs as a one-sided offset (`hE`, 9 values) and the three spare tray cells (`Room`) — both are proof devices, not the construction |

The threshold 4096 is a convention (the certificates exist up to 4099); D's estimate for the room
arithmetic alone is 1024–3072. Lowering it moves computation, not complexity (DS, `VERDICT.md` §6).

## (c) The item whose removal would improve understanding most

**The balance.** Three reasons. (1) It is the one place where the story told (K's "families cancel
by signs, the remainder is paid in notes and change") and the proof verified (the baseline's sorted
greedy with the crumbs as a one-sided offset) are *different arguments*. (2) It is the only group
whose count grew (6.5 → 9 in `ADJ6_TALLY.md` §2.2). (3) Its hidden inequalities (45N ≤ TΔ,
Δ + 20 ≤ 10K, |D| ≤ 6N) are the least explainable numbers left.

**A realistic way: yes, one of two.**
* *Verify the story.* Prove in Lean a "notes and change" theorem: fixed sign patterns per family
  (K's `Foursome.lean`, `Change.lean` and B's pair identities are already LEAN as single files),
  one bound |R| ≤ c·N on the remainder (unpaired members + crumbs + domino quads), notes
  (round(R/2Δ) triples change side, capacity T·Δ, already H8 in substance) and coin change
  (`coin_change`). It would replace `FC/Greedy`'s sorting and the five tile bounds by one remainder
  bound. Count: about neutral (−1 hidden, the offset choice becomes the sign-pattern choice), but
  every sentence of the explainer's balance would be a theorem, and the crumbs would sit on
  alternating sides (K's paper; this is also what made the rules work from 181). Estimate: the size
  of `Coins/Balance.lean` (≈ 300 lines) plus the remainder bound.
* *Tell the proof.* Explain the verified greedy ("biggest first, always against the running total;
  equal small triples at the end keep it close; coins finish") and drop "notes". Zero cost, honest,
  slightly less charming.

I would do the first if one agent is free for a day; otherwise the second. Either way the
explainer must not tell notes and change while the proof does something else.

Runner-up: the shapes and places of fives and sixes (four choices, rows 2–3 of (a)). A cold review
of `PATH_COINS.md` with the hint "every family is a run sliding along the ladders" may grade some
of them D (rule 9) without changing the construction — cheap, worth doing before the storyboard.
Not removable: the square (necessary, C's theorem), the parity switch (K: 589 of 2949 n have crumbs
of one parity only; C2's fine weight removes it at the price of small n and the example).

## (d) Recommendation

**Adopt coins, crumbs, change as the chosen verified version, in place of Free Sixes**, on two
conditions that cost hours, not days:
1. run `scripts/check_coins.sh --full --closed` on a certificate build (the root theorem
   `power_products_coins` has so far been checked with direct `lean` only);
2. produce a kernel-checked worked example **from `Coins.params`** — the smallest n at which the
   frame's hypotheses hold (somewhere in [181, 463]; n = 11 and 39 do not qualify) — plus the
   paper's n = 11 clearly labelled as "the same rules, balanced by hand".

Reasons for: by an honest count 42 → 36; exceptions 9 → 5 and constants 5 → 3; the only residue
class left is d (n mod 4), which is necessary; no loose-exponent table, h, hole pair, window quad,
re-cut, parity lemmas; the cover proof has no cases; the Lean is smaller and imports nothing of
`Slide/` or `Free6/`. Reasons against, to be said aloud: choices did not drop (16 → 17); the balance
grew; I1 is tight; the attractive small examples are not instances of the verified definitions;
certificates still carry everything below 4096.

**Continue or stop:** stop broad exploration. Every candidate after coins relocates (A, B, SS),
trades an exception for small n and the example (C2), or rests on a searched table (Q4)
(`ADJ6_TALLY.md` §8); the §5 criterion of adjustment 6 is met. Continue only the targeted items:
the balance (c), the example (d2), a cold review of `PATH_COINS.md`. One bounded exception worth a
day: a rule generating Q4's 32-row table — the only open question that could change the
architecture (DS: 8 moves instead of 21 if it exists).

## (e) The picture and the story

**The picture:** two vertical ladders — the odd numbers above N/4, and beside them the doubles —
with three coloured strips sliding up them in parallel (triples "2 + 2 = 4", fives
"2 + 2 + 2 = 2 + 4", sixes "4 = 2 + 2"), every stretch left between the strips snapping into coins of
four, and the few numbers that do not fit dropping sideways into a tray: the column of powers of two.

**Outline (12 lines):**
1. The puzzle: write 1, …, 2n as n powers on two sides with equal products (show n = 11).
2. Equal products means every prime appears equally often; sort the bases by odd part into columns.
3. Inside a column the odd primes cancel if the exponents on the two sides have equal sums.
4. The prime 2 counts each exponent by its level: a column is a lever, and the levers must balance.
5. Who is a base: columns with at least three cells; the exponents form two ladders; the count is right to within one.
6. A column asks for one tile of 3, 5 or 6 by its height, then fours — the shopping list.
7. Strips: slide "2 + 2 = 4", "2 + 2 + 2 = 2 + 4", "4 = 2 + 2" up the ladders: all tiles at once.
8. What is left between the strips breaks into coins: four consecutive odd numbers always cancel.
9. The tray: the column of powers of two needs no cancellation; leftovers drop in, and the count makes them fit.
10. One cell too many: it becomes a leftover. One too few: a square must step in, (p²)^σ = p^(2σ) — and it must.
11. Balance the levers: the triples all weigh the same, coins make exact change, one triple turns round if the total is odd (tell the verified balance, see (c)).
12. Proved in Lean for every n ≥ 4096 by these rules; every smaller n checked one by one.
