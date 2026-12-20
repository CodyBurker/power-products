# M4_COMPARISON — three-slide and free sixes, move by move (Agent N, round 2)

**Derived from the verified Lean proofs** `power_products_slide` (`exp/slide-lean` @ 1d9d65b) and
`power_products_free6` (`exp/free6-lean` @ 2307610), through `PATH_THREE_SLIDE.md` and
`PATH_FREE_SIXES.md` (one source, `scripts/make_paths.py`; same worked example n = 39,
kernel-checked in both versions on `exp/example-lean` @ 8814d8d). The tags and the judgement of
what "feels arbitrary" are mine (**PRELIMINARY**: no cold reviewer has graded the paths yet,
`REVIEW_PACKET.md`). Counts of Lean lines are measured on the two branches.

## 1. The diff

Both paths have the same 23 moves. **Identical word for word: Moves 2–9 and 11** (one prime at a
time, bases, count, gadgets, torque, shapes, dominoes, fold and slide, fives). Moves 1, 10, 15, 16,
18, 20–23 differ only in example numbers, Lean names, and the wording of a count or a tag. **The
proofs differ in five moves** (`diff` of the two files: 280 of 857 lines):

| move | three-slide | free sixes |
|---|---|---|
| 12 Sixes | an identity on a window of eight consecutive numbers, in two forms; a reserved block of H windows on each track | one pair of difference 4 and two short dominoes, 4 = 2 + 2; nothing reserved, served in Move 17 |
| 13 Gaps | six gaps (R1, R2, R3, R4, the domino, W); tracks of 16 and 9 blocks | five gaps (R2 and R3 merge into R23); 14 and 8 blocks |
| 14 Shifts | three bits: h, t, top; t has a rule modulo 4 | two bits: h, top; R23 is even by a one-line count |
| 17 Cut and serve | fives take pairs; window quad in two forms, by the bit t | fives and sixes take F + H pairs, sixes also H blocks; window quad in two forms, by the parity of what lies below it |
| 19 Room | eight inequalities | nine inequalities (one more: blocks for the sixes) |

## 2. Tally

| | three-slide | free sixes |
|---|---|---|
| moves | 23 | 23 |
| [CHOICE] | 18 | 16 |
| [CONSTANT] | 7 | 5 |
| [EXCEPTION] | 10 | 9 |
| [HIDDEN] | 12 | 12 |
| MISSING Lean links | 7 | 7 |
| concepts a viewer must hold (`CONCEPTS.md`, round 1) | 27 | 25 |
| blocks in the layout, track O + track V | 16 + 9 | 14 + 8 |
| gaps to make even | 6 | 5 |
| one-step shifts (free bits) | 3 | 2 |
| tile identities to remember (triple, quad, five, six) | 5 (the six has two) | 4 |
| written-out tile forms whose torque is bounded | 8 | 7 |
| spec fields: position + parity | 8 + 6 | 9 + 5 |
| Lean, construction-specific part | `Slide/` 3483 lines, 209 theorems | `Free6/` 1707 lines, 97 theorems, **on top of** the reused half of `Slide/`; LF's estimate for a stand-alone version: about 2600 |
| Lean, cover proof on the main path | 840 lines | 459 new + 288 reused |
| Lean, position proof | 461 lines | 161 new + the reused part of the 461 |
| Lean, shared frame (`LN/`) | 3094 lines, 230 theorems | the same |
| small n: values in 3..4095 where the rules fail (Lean evaluation) | 107, all ≤ 437 | 104, all ≤ 437 |
| small n as proved | 4093 certificates (294 MB), threshold 4096 | the same |
| smallest n where the exact rules work | 39 (kernel-checked) | 39 (kernel-checked) |
| mechanisms inactive at n = 39 | 8 (the change of order of a triple is active) | 8 (the change of order is inactive) |
| path text reproduces the Lean inventory (`scripts/path_rules.py`) | 80 values of n, 0 differences | 80 values of n, 0 differences |

**Hidden work** is the same twelve items in both: the count of bases (160 lines), the board count
with gadgets (212), the column statistics F, H, m with explicit error terms (292), heights ≥ 3
(57), the square inside R1, the parity of W (needs the parity of m), the count modulo 16 behind
"the pairs come out even", the cover bookkeeping, the position inequalities, the purse's three
numeric conditions, the torque bounds per tile form, and the 4093 certificates. Free sixes
shortens two of them (cover, parity of the gaps) and lengthens none in kind.

## 3. What a viewer gains and loses

**With free sixes, gains.** The six stops being a foreign object: five = triple + one pair,
six = one pair + two short dominoes, both made from what the gaps are cut into anyway. One
identity, its second form, one reserved block per track, one gap, one bit and the only rule
"modulo 4 of 2a + 1 + 3σ" disappear. The example is calmer: at n = 39 no change of order of a
triple is needed.
**With free sixes, losses.** The six is promised in Move 12 and delivered in Move 17, whose
service order grows to four clauses (pairs first, lowest blocks re-cut first, fives before sixes,
sixes take the lowest blocks left). A six can consist of six odd numbers (n = 54), which looks
unlike the n = 39 six. The bit t is not gone: it survives as the parity that selects the form of
the window quad, and the window now sits in the middle of a gap instead of at its bottom.
**With three-slide, gains.** A six is one self-contained picture (eight consecutive numbers), and
every tile is in place before the gaps are cut. **Losses:** exactly the items listed above.

## 4. Recommendation

**Free sixes, as the version to explain and to simplify further — by a modest margin.**
Reasons: (1) it is never worse in a tag count and removes the two least derivable items of the
three-slide path (the window-of-eight identity with its second form, and the rule for t);
(2) its new idea is a repetition of an old one (stretch by dominoes), so the concept count drops;
(3) it is kernel-checked end to end and on the same example; (4) its Lean is smaller in the two
places where the versions differ. Against overstating it: the number of moves, the hidden work,
the MISSING links and the small-n situation are unchanged; the saving in Lean is modest; and
**none of the three steps that feel most arbitrary is touched by the choice** (section 5). Free
sixes is the better telling of the same proof, not a simpler proof. Keep three-slide as the
verified fallback; the choice should be confirmed by a cold review of Moves 12, 13, 14, 17, 19.

## 5. What still feels arbitrary in free sixes, and what would remove it

1. **The window quad and its two forms** (Move 17; two [EXCEPTION], the field `room`). It repairs
   a parity that no cut into dominoes can change: the number of free odd exponents modulo 4, which
   depends only on n mod 16 (window needed for n ≡ 0, 2, 3, 5, 6, 9, 12, 15; TESTED on
   n = 1000–1015 and 4096–4111). *To remove it,* that number would have to be a multiple of 4 in
   every class, or a known mechanism would have to do the same job. One does in part: a hole in a
   gap with an odd number of members below it turns a domino into a pair of difference 4 (the
   hole pair of Move 16), which flips the same parity. Where a single odd exponent leaves the
   track anyway, it can be moved: for n ≡ 9, 12, 15 (mod 16) take N − 3 instead of N − 1 as the
   loose exponent, with the ready-made pair {N − 5, N − 1}, and no window quad. TESTED
   (`scripts/hole_for_window.py`, `data/hole_for_window.txt`: all 162 such n in 438..1300, both
   versions, complete solutions; exact products up to n = 470). For n ≡ 0, 3, 6 (mod 16) no
   single odd exponent leaves the tracks (the loose exponent is even or is 2^t), for n ≡ 5 the
   square cannot do it (all odd squares sit at the same parity of offset), and n ≡ 2 has the
   group 1 + (N − 2) = N − 1 (not examined). In general: with o free odd exponents, o ≡ 2 (mod 4),
   the cut closes exactly when an odd number of odd pairs of difference 4 is formed; a re-cut
   makes two, a hole makes one. So this route does not remove the exception; it
   would split it. *What can be done now:* say the two forms as one rule (two odd numbers at
   equal distance from the centre of the bottom domino of W, chosen so that an even number of
   members remains below).
2. **The tables by n mod 8** (Moves 5 and 15: three gadgets, two residue sets; three [EXCEPTION],
   two [CONSTANT]). *To remove them from the story* one sentence would have to be a theorem:
   "after the rigid tiles, a track with an odd number of free members gives up its top member;
   what is given up goes to the number 1 — one member: 1^z; two members: 1 + (N − 2) = N − 1;
   none: 1^(2^t)". The parities are already proved (`r4_par`, `w_par`, `Params.Facts`); what is
   missing is the statement in this form (Lean defines θ and zv by residues). That is a
   refactoring of definitions, not new mathematics; the square for n ≡ 1 (mod 4) stays an
   exception because the count of bases is off by one there (Move 4), and would go only with a
   different rule for who is a base.
3. **"Large enough" and the small cases** (Moves 19 and 22: nine inequalities, the constant 4096,
   4093 certificates that this construction did not produce). *To shrink it:* the specs hold for
   every n from 438 to 4095 (Lean evaluation, all 3658 values), and the rules fail for 104 values
   below. If the nine inequalities were proved from 438 on — or checked by kernel evaluation on
   438..4095, as `general_route` does for single n — the statement would become "the rules work
   from 438 on and from 39 on with 104 exceptions", and only those exceptions would need foreign
   solutions. Not attempted; feasibility of the kernel evaluation is unknown.

Smaller ones, common to both versions: the fives' shifted block b + 4 and the order of service
([CHOICE]); the order in which a tile's members are written on its column, which fixes D
([CHOICE]); the change of order of one triple ([EXCEPTION]); the coin values 0, ±6, ±8, ±10
([CONSTANT]). Each is a legitimate choice with a stated reason, none is forced.
