# Lowering the threshold: plan and cost model (2026-12-05, after M1)

State: `power_products_ge` (Lean) covers n ≥ 2⁵⁶ + 42000; `solution_of_le_1000` covers n ≤ 1000.
Gap: 1000 < n < 2⁵⁶ + 42000.

## Cost model (measured, `research/plan_full_lean.md` §2, `lean_big_certificates.md`)

- Per-n certificates (cube format): ≈ 1.6 s + 0.6 s per 1000 n of kernel time, ≈ 7 bytes per n.
  Total up to N₁: ≈ 3·10⁻⁴ N₁² s and 3.5 N₁² bytes. N₁ = 10⁴: 8 CPU-h, 350 MB;
  N₁ = 2·10⁴: 33 CPU-h, 1.4 GB; N₁ = 5·10⁴: 210 CPU-h, 9 GB. 4 cores here.
  ⇒ per-n certificates are only feasible to N₁ ≈ 1–2·10⁴ (storage needs compaction even then).
- Any per-n *hypothesis* check (O(#classes) ≈ 10⁴ kernel steps ≈ 0.5–1 s) is too slow above
  ≈ 10⁵–10⁶ n values. ⇒ above N₁ the general theorem must be checked on **A-intervals**
  (supplies at the low end, demands at the high end, as `threshold.py` does): ≈ 3000 intervals
  of ratio 1.01 reach 2⁵⁶.

So the target is a general Lean theorem whose hypotheses are worst-case, interval-checkable
inequalities, valid from n ≈ 1–2·10⁴, plus per-n certificates below.

## Route: M2 = M1 with small-n fixes (reuses the M1 Lean library)

M1's real construction (Python) works from ≈ 2·10⁵; its Lean lemmas are cruder (2⁵⁶). The binding
parts at small n and their fixes:

| Part | M1 limit | Fix (M2) | Status |
|---|---|---|---|
| singletons need 2 holes each in the top interval I (|S| ≈ 300–800 vs |I| ≈ 0.047A) | n ≈ 2·10⁵ | **difference matching**: each singleton e takes a near rough o(e), preferring a difference d for which an unmatched pair is open; two pairs of equal d form a square, no holes. Only ≤ #distinct-d open pairs need I | DONE (prototype): sopen ≈ 10–50 of |S| ≈ 500–800 |
| odd row tops T need triples high in I | n ≈ 2·10⁴ | pair T cells at half shift, group by difference like the singletons | DONE (prototype) |
| row leftover pairs with d = 210m large (> |I|) | n ≈ 2·10⁴ | send both cells back to the singleton matching (retry loop) | DONE (prototype) |
| Lemma C needs 210 blocks per absorber family (≈ 900 blocks ≈ I/8 ⇒ A ≳ 1.6·10⁵ in the Lean lemma; prototype NBLK = 220 fails below n ≈ 3·10⁴) | n ≈ 3·10⁴ | **dyadic completeness** (Lemma C*: 1 ∈ C and Σ_{c ≤ 2^j} c ≥ 2^{j+1} − 1 ⇒ complete), with small coefficients from small-class chunk squares instead of blocks | DONE (prototype): 4 blocks + a doubling chain of ≤ ~10 medium squares per direction |
| absorber AB counts: K + overhead ≤ Φ(A/18) ≈ 0.0127A vs K ≈ 0.0095A | margin 0.0032A | removing the +210 overhead (C*) | with C* |

Prototype: `research/scratch/m2/construct_m2.py` (copy of M1's with these fixes). Independent
check (`verify.check`) OK at n = 8000, 10000, 14000, …, 22000, 24000, 28000, 40000, 100000 and every
n = 32000..120000 step 4000. Fails at 3000–6000 (no free rough cell near the top / partner pair).
Sweep 8000..60000 step 53: `research/scratch/m2/sweep_8k_60k.log`.

## Gates (cost-conscious; stop at each)

1. **G1 (Python, cheap):** M2 construction works end to end on a contiguous-sample range from
   ≈ 1–2·10⁴ (C* + row-leftover fix). Then a worst-case evaluator of M2's conditions (exact Φ,
   actual Ψ, interval demands) — the lowest A where they hold is the provable threshold.
   Gate passes if that is ≤ ≈ 2·10⁴ in n (else: rethink, e.g. certificate compaction to raise N₁).
2. **G2 (Lean):** generalise the M1 lemmas to M2 with explicit (non-asymptotic) hypotheses;
   a kernel interval checker for [A₁, 2⁵⁶] replaces the asymptotic `omega` step.
3. **G3 (Lean):** per-n certificates 1000 < n < N₁ (compacted), then `Main.lean`.

## G1 findings so far (2026-12-05)

**Construction (Python):** sweep 8000..60000 step 53 (982 values): 939 OK, 43 failures, all at
n ≤ 18706; every sampled n from 18759 to 59963 passes the independent check.
Failure kinds below 19000: no free rough cell near A for a singleton, a partner pair not fitting
in I, and too few (e1,e2) gadgets for the absorber (`W too large`).

**Provability is the real gate.** The prototype's success rests on greedy choices whose
worst-case guarantees are weak:

- *Difference matching.* In practice only 10–60 pairs stay open, but the provable bound is
  "one per distinct difference", i.e. up to the window width W ≈ 4.4(|S| + |forb|) of the
  near-rough lemma (hundreds to thousands). That does not beat M1's worst case.
- *Provable alternative:* give each open pair (a, a + d) a partner pair (o, o + d) of unused rough
  cells in (A/6, A] instead of room in I. For d coprime to 210 there are 15 candidate o per 210
  integers, and each used cell kills ≤ 2 candidates, so the condition is
  15·⌊0.83A/210⌋ ≳ 2·(4|S| + …), i.e. A ≳ 136|S|.
- With the provable leftover bound |S| ≲ 3Ψ(A) + 102 (refinement R, `threshold.py`) that gives
  A ≳ 400Ψ(A), roughly A ≈ 5·10⁵ (n ≈ 2.5·10⁵). With actual |S| (≈ 1.3 per class) it would be
  ≈ 10⁵, but actual |S| is not interval-checkable.

**Consequence for the architecture** (to decide at the gate):

- (a) worst-case interval-checked M2′ from n ≈ 2.5·10⁵ (estimate; to be computed exactly);
- (b) per-n *light* certificates (the partner list, ≈ |S| numbers per n) checked by Lean against
  a general M2 lemma with exact per-n accounting, for 10⁴ ≲ n ≲ 2.5·10⁵. Estimated ≈ 1–2 s
  kernel time and ≈ 2 KB per n, i.e. 3–6 CPU-days and ≈ 500 MB. Heavy;
- (c) full certificates for n ≲ 10⁴ (≈ 8 CPU-h, needs compaction).

Estimate of (a) with the crude bounds (|S| ≤ 3Ψ(A) + 102, 15 partner candidates per 210, 2 kills per
used cell): A = 2·10⁵ fails (supply 11857 vs demand 21024), A = 5·10⁵ holds (29643 vs 26496).
Other conditions (rows, Z) are not yet included.

**Gate G1 decision needed (owner):** the construction reaches n ≈ 1.9·10⁴, but the provable
(interval-checkable) threshold is ≈ 2.5·10⁵ in n. Closing 10⁴–2.5·10⁵ costs either light per-n
certificates (b, days of CPU) or research on sharper worst-case lemmas (leftover bound, kill
count) of uncertain yield.

(b) is the expensive part, and it shrinks only if the worst-case bounds of (a) get sharper
(leftover bound, kill count). That is the research question for the next step.

## Idea M3: class-free exponent partition (2026-12-05, measured, not yet prototyped end to end)

Owner's preference: a parsimonious proof with a low floor; keep costly per-n checks minimal.

Observation: the gap between "works" and "provable" comes from the class machinery on the
exponent side (Ψ(A) classes, chunk leftovers, singletons, greedy matching). It may not be needed.

**Partition.** Sort E, pair consecutive elements, group the pairs by gap g, join consecutive
equal-gap pairs into squares of shape (g, q). E contains every rough number in (A/6, A] and all
of (A, N − j], so gaps are ≤ 10 and at most one pair per gap value is left over
(patched inside the top interval, which is a run of consecutive integers).

Measured (`research/scratch/m2/gap_pairing.py`, log `gap_pairing.log`):

| n | squares | leftover pairs | distinct shapes | squares not in an equal-shape pair | AB gadgets | Σq / N | q max |
|---|---|---|---|---|---|---|---|
| 2000 | 498 | 2 | 86 | 58 | 283 | 1.61 | 476 |
| 5000 | 1246 | 6 | 139 | 106 | 715 | 1.90 | 982 |
| 10000 | 2497 | 4 | 182 | 117 | 1428 | 1.79 | 1266 |
| 20000 | 4996 | 6 | 258 | 174 | 2851 | 2.14 | 4914 |
| 50000 | 12495 | 8 | 383 | 273 | 7117 | 2.15 | 9536 |

So only ≈ 100–300 squares are irregular (M1/M2: ≈ 0.05A row squares plus hundreds of singletons),
against thousands of absorber (AB) gadgets.

**Balance.** Non-AB gadgets take equal-shape square pairs (exact cancellation, as now). The AB
absorber takes the irregular squares. Its completeness ladder can be built inside the top interval
I: a short doubling ladder of shapes (1, 2^j) (cost ≈ 4√|I| cells), then squares of shape (1, Q),
Q ≈ |I|/2, giving coefficient sum ≈ |I|²/8. Needing ≈ N per basis direction gives |I|² ≳ 32N,
i.e. n ≳ 10⁴ (|I| ≈ 0.047A).

**Provable bounds (rough, to be checked):**
- leftover pairs ≤ number of gap values ≤ 10: clean;
- irregular squares: within one gap value they have distinct q with Σq ≤ N, so ≤ √(2N) each,
  ≤ ≈ 14√N in total; needs 14√N + ladder ≤ #AB ≈ 0.074A, i.e. n ≳ 3·10⁴. The measured count is
  10× smaller, so a sharper count would bring this to ≈ 10⁴;
- no Ψ, no classes: conditions are closed-form in A, so no interval checker is needed.

**Floor of this route:** ≈ 10⁴ (the top interval must supply long coefficients), unless another
source of long coefficients is used. Lean impact: `layout`, `cancel_pairs`, `absorb`, Lemma C stay;
Lemma E and the selection part of Lemma Z are replaced by simpler statements.

Next (if approved): prototype M3 end to end in Python, then compute its exact provable threshold.

## M3 prototype result (2026-12-06): gate G1 passed

Full report: `research/scratch/m3/REPORT.md`. Construction `research/scratch/m3/construct_m3.py`.

- Works (independent check) for **every n in [5198, 14000]** and every sampled n up to 198901.
  Below 5198 the designed region does not fit in the top interval (floor of this family ≈ 5000).
- **Provable threshold n ≥ 8909** (A ≥ 16920) with the refined twin bound (mod-210 residues) and
  sharper layout facts; n ≥ 27850 with only the layout facts Lean has today. Binding: twin supply.
  A design extension D2 (half-AB pairs, not implemented) is estimated at n ≈ 6700.
- Conditions are closed-form in A (Φ bounds and one integer square root); no Ψ, no interval checker
  for the construction itself. The sharper layout facts may need a small monotone grid check,
  because the Φ error terms of ≈ 50 tiles are not negligible at A ≈ 17000 (to be settled in the
  proof document).
- Correction: E can have one gap in 11..20 (missing swap cell); handled.

**G2 (Lean) started:** proof document `research/m3_proof.md` (then an independent audit), and the
statement-stable Lean pieces (gap pairing, twinless counting) by sub-agents.

## Layout prerequisite (2026-12-06, owner's question)

The thresholds above (8909, 27850) did **not** account for the hypothesis of the Lean theorem
`layout`. It was `10 ^ 6 ≤ n`; by recompiling the unchanged proof it is now `42000 ≤ n`
(exact limit of the proof: 41821; binding step `103 A ≤ 100 (2n − j)` from `gcount_linear`'s
worst-case error of ≈ 101.5 gadgets). So:

| Stage | M3 conditions hold from | layout available from | theorem threshold |
|---|---|---|---|
| today's Lean layout | 27850 | 42000 | **42000** (layout binds) |
| + sharp layout facts on [8909, 42000) | 8909 | 8909 (to be proved) | **8909** |
| `layout_low` in Lean (2026-12-06), paper A₀ = 16122 | 8462 (paper, `research/m3_proof.md`) | **8462 (PROVEN, `PowerProducts/LayoutLow.lean`)** | **8462** (layout no longer binds) |

Work item "layout_low": the layout size facts for 8909 ≤ n < 42000. Options: (i) kernel grid check
of exact `gcount r A` (monotone in A) on a geometric grid, 4 residues r; (ii) sharper
`gcount_linear` (all tiles including t0, better error term). To be costed in `research/m3_proof.md`.
If neither is cheap, per-n certificates would have to reach 42000 (≈ 150 CPU-h, 6 GB: not acceptable),
so this item is on the critical path.

**Update 2026-12-06:** done. `layout_low (n) (hn : 8462 ≤ n)` in `PowerProducts/LayoutLow.lean`
(grid route: exact count to A = 40000, 44 monotone room intervals on [16122, 40000],
`gcount_linear` above). The layout prerequisite is now n ≥ 8462 in Lean and no longer binds.

## Threshold choice for the Lean theorem (2026-12-06)

Owner asked whether to accept n ≥ 8690 (A ≥ 16570, where the lag bound alone gives (T)) if that
simplifies formalisation. Checked (`research/scratch/m3/proof/n_of_A.py`): A = 16570 ↔ n₀ = 8690;
the closed form for (T) (κ, Γ, one integer square root) starts at A = 16818 ↔ n₀ = 8818.

| target | (T) on the low end | new Lean for (T) beyond the closed form |
|---|---|---|
| n ≥ 8462 (A ≥ 16122) | exact K_g (`twinless_D_exact`, already PROVEN), 4 `decide` intervals | node G-T, ≈ 40 lines |
| n ≥ 8690 (A ≥ 16570) | lag K_g (`twinless_D_lag`, PROVEN), still a grid on [16570, 16817] | same size as G-T |
| n ≥ 8818 (A ≥ 16818) | closed form only | none |

Decision: 8690 removes nothing (the grid on [16570, 16817] remains, only the bound used in it
changes). Only 8818 removes node G-T, and that saves ≈ 40 lines of `decide`, because the exact bound
is already in the library. Target stays **n ≥ 8462**; fallback is n ≥ 8818 (one constant) if G-T
turns out awkward. The finite certificate range (to 10 000) covers either choice.
