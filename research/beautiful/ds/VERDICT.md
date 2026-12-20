# VERDICT — is a deeper, simpler construction still realistically discoverable? (Agent DS, 2026-12-20)

**Nothing in this file is LEAN.** Labels: PAPER (argument written here), TESTED (exact check:
permutation of 1..2n and prime-by-prime equality, no search, no fallback; range stated), DEAD.
Baseline: free sixes (`Free6/`, `origin/exp/free6-lean` 2307610). Trail and test table: `LOG.md`.

## 0. Direct answer

**Inside the column frame: no.** I found no construction that is materially simpler than free
sixes, and I found reasons why the remaining devices are forced. Confidence about 80 %.

* The two motions are not redundant. A slide pairs two odd numbers of the same class mod 4, so a
  slide run has even length; a fold pairs opposite classes and has any length. Trading one triple
  between them — slide (h) — is the parity valve. A design with one motion has to find the valve
  somewhere else, and the only place left is the packing.
* I built that design to check (candidate **SS**, §3: one slide, fives from three runs, no
  fold). It passes the exact check for every n in [870, 12000] and samples to 300000. It has a
  simpler layout and no re-cut, but one parity rule more and an exception in the packing.
  Verdict: it relocates complexity. I do not recommend formalizing it.
* One small simplification does survive (**B1**, §2): stack every tile so that its torque is
  even. The parity switch disappears, and with it the only definition of the layout that
  depends on a sum over the whole inventory. TESTED on free sixes, every n in [438, 8000]. It
  is cheap in Lean and I recommend considering it.
* Counting binary devices (informal): a design of this kind needs one for "the slide run is
  even", one rule for the odd tops, and one tile for the type bit (window quad). Free sixes has
  exactly these three. SS has four.

What would change this verdict: a parity valve for a single slide that leaves the packing alone
(§3.5 says why I could not find one); a way to make triples without an element of S; or a frame
other than columns (L6, not pursued: no concrete idea).

## 1. The leads, ranked

| rank | lead | decisive evidence | verdict |
|---|---|---|---|
| 1 | L4 balance → **B1** even orders | D ≡ Σ positions of the odd exponents (mod 2); every tile has an even order; TESTED [438, 8000], 0 failures | **improves understanding (small)**; cheap |
| 2 | L1 free fives → **SS** single slide | a five without S exists as a run family; then 3T + 2F ≤ 2\|S\| with room ≥ 10 (n ≥ 438); TESTED [870, 12000] | works; **relocates** (packing trade (h′), radius rule (d)) |
| 3 | L5 threshold | rules fail last at n = 122 (n ≢ 1 mod 4) and, by the square rule alone, at n = 437 | assessment in §5; presentational gain only |
| 4 | L1 "fold alone" | height-3 columns exceed the fold's labels for 2086 of 5563 n in [438, 6000] | DEAD (count) |
| 5 | L1 "five from leftovers, like the six" | odd size ⇒ one ghost corner: a five is never a set of dominoes | DEAD (N's A4, U §1.6) |
| 6 | L3 avoid the window quad | o₁ = #{odd exponents ≡ 1 mod 4} changes parity only by fold triples and mixed quads; it follows n mod 16 | DEAD: a Z/2 invariant needs one binary device; one quad is the cheapest |
| 7 | L2 one rule for the count classes | F's A2 parity: 1 in a tile needs \|O\| odd, 1^(2^t) needs \|O\| even | DEAD as a device; best reading is CL's "1 takes the odd tops" |
| 8 | L4 orientation by symmetry | one left-over fold triple weighs ≈ 7N/6, the bank reaches ≈ 0.41N | DEAD: the sorted greedy is the shorter statement |
| 9 | L6 other architecture | — | not pursued |

## 2. B1 — even orders, no parity switch (PAPER + TESTED)

**Lemma.** For a tile on consecutive cells, D = Σ position·sign·exponent ≡ Σ of the positions of
its odd exponents (mod 2). *Proof.* Reduce each term mod 2. ∎

So D is even as soon as the odd exponents sit on positions with an even sum:

| tile | order, bottom to top | D |
|---|---|---|
| fold triple | s, v, b | −(2s + v) = −(4σ + 4a − 4), the same for all |
| slide triple (unchanged) | s′, v′, b′ | b′ − s′ = 4(c + h + ι), the same for all |
| 1-triple | 1, N − 2, N − 1 | −N |
| five | v, x, b + 4, x + 4, s | 2x + 2s − 2v + 4 |
| free six with a V-domino (unchanged) | x, x+2, w+4, w, x+6, x+4 | 2 − w |
| quad inside one chain (unchanged) | — | even |
| window quad; hole pair against a V-domino | the two odd exponents two cells apart | 2w + 6; 2(o − w) + 4 |

One restriction: a six made of six odd exponents has odd torque in every order (0 + … + 5 = 15).
So the sixes must take V-dominoes and the fives the re-cut pairs. N's builder does this, and
there are enough (v ≥ H + 1 is the field `w` of `Position6`).

*What it removes.* The parity switch (NARRATIVE Stage 12 and A6; U's F4 "the parity of Σ D must
be set by hand"). Both triple families now have constant torque, so each cancels in pairs.
*TESTED.* `b1.py --free6` = N's builder with four orders changed and the switch deleted (an odd
torque raises Fail): every n in [438, 8000], 0 failures (`data/b1_free6_438_8000.txt`); on
[3, 437] it gives 329 passes, the same number as the unchanged builder.
*Lean obligations relative to `Free6/`.* `Layout`: three orders; delete `switch` and `core`;
`sixPairs := d4.take H`, `fivePairs := d4.drop H` (today the fives come first, so sixes can be
all odd). `Balance`: new D formulas; `hpar6` becomes "every block is even"; `hM6` is unchanged
(|D| ≤ 3N holds for the new orders); `hsmall6` and `BankSpec6` unchanged. `Cover`: exponent
lists up to permutation only. `Position`, `Parity`, `Pack`: unchanged.

## 3. Candidate SS — single slide, run fives (TESTED; verdict: relocates)

### 3.1 Idea: runs add up
Odd exponents advance in steps of 2, even ones in steps of 4. A family of tiles is a set of
runs, all going up, whose steps balance:

    triple   x + (x + 2δ) = 2x + 2δ                      2 + 2 = 4
    five     x + (x + 2F) + (x + 4F) = y + v             2 + 2 + 2 = 2 + 4
    six      (w + 4) + x + y = w + (x + 2) + (y + 2)      4 = 2 + 2      (free six, unchanged)

The five uses no element of S and no triple. That is what gives the single slide room: with
fives made from triples it needs 3m ≤ 2|S|, which fails for 2290 of the 5563 n in [438, 6000]
(U's critical case); with run fives the room 2|S| − 3T − 2F is at least 10 there (`counts.py`).

### 3.2 Layout (b₀ = σ + 2ε; T_s, F, δ in §3.3)

| chain | block | from | elements |
|---|---|---|---|
| O | e (ε) | σ | ε |
| O | slide, left ends | b₀ | T_s |
| O | **gap** | b₀ + 2T_s | δ − T_s ∈ {0, 2} |
| O | slide, right ends | b₀ + 2δ | T_s |
| O | fives' three runs | x_X = b₀ + 2δ + 2T_s | 3F |
| O | **gap A** | x_X + 6F | δ exactly |
| O | fives' y | y₀ = b₀ + 4δ + 2T_s + 6F | F |
| O | **gap B** (hole p² when ε = 1); N − 1 (θ) | y₀ + 2F | rest |
| V | 2e (ε); **gap W1** | 2σ; 2b₀ | ε; δ/2 |
| V | slide sums | 2b₀ + 2δ | T_s |
| V | fives' v | v₀ = 2b₀ + 2δ + 4T_s | F |
| V | **gap W2**; z (zv); N − 2 (ι) | v₀ + 4F | rest |

O has 8 blocks and V has 5 (free sixes: 14 and 8). Sixes: V-dominoes from the bottom of W1,
blocks from the top of A. Window quad: bottom V-domino of W2 with its neighbours in B. Square:
largest odd p with p² ≤ 7N/8 (in B); e = σ. Counts ι, θ, zv, z as in free sixes.

### 3.3 Parities (PAPER)
* (h′) x + (x + 2δ) ≡ 2 (mod 4) forces δ even, so adjacent runs need **T_s even**. Let T, F₀ be
  the numbers of columns of height ≡ 3, 1 (mod 4). If T − ι is odd, one column of height ≡ 0
  (mod 4), at least 8, takes a triple and a five instead of two quads (8 = 3 + 5):
  T_s = T − ι + h′, F = F₀ + h′.
* (d) W1 has δ/2 elements, so **δ ≡ 0 (mod 4)**: δ is T_s or T_s + 2.
* Gap A has δ elements for every n: (y₀ − x_X − 6F)/2 = δ.
* (top) |B with hole and top| ≡ |O| + ε, and W2 by the cell count, as CL's laws (L2), (L3).
* Second level as in FREE6 Theorem F′: |X| ≡ 2H (mod 4); window quad iff the number of
  O-dominoes is odd; hole pair as before. The fives need no pairs, so there is no re-cut.

Devices used on n ∈ [4096, 12000], step 5 (1581 values): (h′) 681, (d) 796, window 792, hole
pair 197.

### 3.4 Positions and margins (TESTED, `margins.py`)

At n = 4096: σ = 2049, T_s = 546, δ = 548, F = 137, H = 68. O: left ends 2049–3139, gap 3141,
3143, right ends 3145–4235, fives 4237–5057, A 5059–6153, y 6155–6427, B 6429–8191.
V: W1 4098–5190, sums 5194–7374, v 7378–7922, W2 7926–8186, z = 8190.

| obligation | n = 4096 | least, n ∈ [4096, 12000] step 5 |
|---|---|---|
| W2 has ≥ 2 free elements (2\|S\| − δ − 2T_s − 2F) | 66 | 64 |
| H ≤ V-dominoes of W1 = δ/4; H ≤ blocks of A | 69 spare | 67 |
| y-run below the top; B non-empty | 882 elements | 879 |
| square between the y-run and W2 (places) | — | 218 below, 396 above |
| coins K ≥ 2; 10K − \|residual\| | 288; 2374 | 284; 1814 |

Leading order: the room in V is N/120. It is the tightest margin, 66 at n = 4096 against 101
for the tightest margin of free sixes.

### 3.5 Tests, concepts, cost

| what | range | failures |
|---|---|---|
| `ss.py` | every n ∈ [2001, 12000] | 0 |
| `ss.py` | every n ∈ [30, 2000] | 198, last n = 869 (untuned square rule) |
| `ss.py --step 37`, `--step 4001` | 757 values to 40000; 65 values to 300000 | 0 |
| `ss.py --even` (with B1) | every n ∈ [870, 12000] | 0 |

| | free sixes | SS |
|---|---|---|
| triple families | fold and slide, and why two | slide |
| five | fold triple pushed by 4, plus a pair of difference 4 | three runs = two runs |
| pairs of difference 4 | F + H needed; V-dominoes, hole pair, re-cut | H needed; V-dominoes |
| parity | (h), (top), window quad | (h′), (d), (top), window quad |
| packing | head by height mod 4 | the same, plus 8 = 3 + 5 on one column |
| square | largest odd p² ≤ n, in the slide's free centres | largest odd p² ≤ 7N/8 |
| position inequalities | 9 | about 6 |
| rules work from | n = 438 | n = 870 (untuned) |

Why (h′) cannot be avoided (PAPER): a block of 2T consecutive odd numbers has T of each class,
and slide pairs use two of one class, so T is even. With T odd one odd number is stranded between
the runs. I tried to absorb it with a fives' run (works only if F is odd), with a lone fold
triple σ + 2σ = 3σ and with a long quad; each needs a coincidence of block ends that fails for
some n. Only a trade of counts is left, and every trade (8 = 3 + 5, 9 = 3 + 6) is in the packing.

*Lean obligations relative to `Free6/`.* New `Layout`, `Position` (≈ 6 fields), `Parity`,
`Cover` (shorter chains), `Balance` formulas; disappear: the fold families, `d4`, `recuts`,
`fivePairs`, the domino, R1/R23/R4. **New in the generic layer:** the inventory and packing
theorems must allow one column with head 3 + 5. That is a rewrite the size of `Free6/` (≈ 1700
lines) plus a change in verified packing code, for a lateral move.

### 3.6 Five sentences (sentences 1–3 and 5 as in FIVE_SENTENCES.md)
4. *Runs add up.* The odd exponents step by 2 and the even ones by 4, so T consecutive odd
exponents plus the next T are T consecutive even ones (the triples), the next three runs of F
add up to a run of F odd and a run of F even exponents (the fives), and a long domino against
two short ones is a six; the gaps close into dominoes because the number of triples is made even
(one column of height 8 takes 3 + 5 if needed), the slide's radius is a multiple of 4, and the
leftover exponent is the top of the odd gap.

## 4. The dead leads, in one paragraph each

**Fold alone, slide alone (L1).** A triple holds one element of V. A fold s + v = b has
v < 3N/4; a slide s + b = v with b > N/2 has v > 3N/4. Each family owns half of V, ≈ N/16.
Columns of height exactly 3 number ⌊N/16⌋ + b₂; `counts.py` gives c₃ − |V ∩ (N/2, 3N/4)| ∈
{−1, 0, 1}, positive for 2086 of 5563 n, and T − |V_half| ≥ 2 for every n in [438, 6000].
**Window quad (L3).** Slide triples, O-dominoes, pairs of difference 4, run fives and free sixes
hold an even number of exponents ≡ 1 (mod 4); fold triples and quads o + o′ = v + v′ an odd
number. The parity of what is left follows n mod 16 (CL), so some tile of odd type must be used
conditionally. (h) could do it, but (h) is already spent on the slide's length.
**Count classes (L2).** No new device. The four behaviours are the four values of (|O| mod 2,
free V mod 2); CL's statement "the number 1 absorbs the odd tops" is already the uniform rule.
**Symmetry instead of the greedy (L4).** Runs cancel in pairs or fours (U §1.6), but a family of
odd length leaves one tile, and one fold triple outweighs the whole bank.

## 5. L5 — the threshold and the small cases

TESTED (N's `build.py --free6`, n ∈ [3, 437]): for n ≢ 1 (mod 4) the last failure is n = 122.
For n ≡ 1 (mod 4) the last failure that is not the square is n = 85; the 30 failures in
[209, 437] are all "the largest odd square ≤ n is not among the slide's free centres". So 438
is the square rule; everything else works from 123.

In Lean, n₀ = 4096 enters in three places: (1) `base_params` — `13 ≤ tl`, `63 ≤ p`,
`64·p ≤ n` — with the C3 bounds; (2) the constants of `pos_P4`, `pos_P5`, `pos_r4` (margins
400, 608, 400, chosen for 4096); (3) the hypothesis `4096 ≤ P.n` carried by `Params.Base` and
`Facts` in the cover and parity proofs (I did not audit which steps use it). The specs
`Position6`, `Parity6`, `BankSpec6` themselves are closed arithmetic in `params n`.

* *Analytic threshold lower.* CL's paper threshold is N ≥ 2000; the square needs N/12 against
  2.83√N, positive from N ≈ 1200. So a theorem for n ≥ 1024 looks reachable by re-tuning (1) and
  (2) — an estimate, not checked in Lean. It would cut the certificates from 4093 to 1021.
* *n ≥ 438 by the construction.* The window [438, n₁) needs the 17 spec fields evaluated in the
  kernel for each n, and (3) restated without 4096. That replaces 3658 certificates by 3658
  evaluations: the computation moves, it does not shrink.

Recommendation: do neither for the proof. State the facts in the explainer: proved from 4096,
the rules work from 438, and the cause of 438 is the square.
