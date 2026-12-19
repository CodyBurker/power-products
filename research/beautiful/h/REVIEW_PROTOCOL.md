# Review protocol (Agent H)

How I review a candidate proof (or a candidate lemma) that the orchestrator sends from agents
A–G. The review produces one file `research/beautiful/h/reviews/<candidate>.md` with a verdict on
three *separate* axes (MISSION §3, §15): **correctness / confidence**, **elegance (tier and
scorecard)**, **formalization status**. Statuses: LEAN, PAPER, TESTED, CONJECTURE, OPEN, REFUTED.

## 0. Intake

1. Pin the candidate: branch + commit hash + file(s). Review that snapshot only.
2. Write down, before reading the proof, the *statement* in my own words, with all quantifiers:
   for which n (all n ≥ n₀? which residues? which N mod 8?), what is constructed, what is assumed.
   If the statement cannot be written in three lines, that is finding #1.
3. Draw the dependency graph: every lemma used, with its status as the author gives it.
   Any OPEN/CONJECTURE/TESTED node on the path to the main claim caps the claim's status.

## 1. Independent re-derivation (correctness)

- Re-prove every lemma I can on paper *without* looking at the author's proof first; then
  compare. A step I cannot reconstruct is flagged, not skipped.
- For every "clearly", "similarly", "by symmetry", "w.l.o.g.", "the other cases are analogous":
  write the case out or test it.
- Re-implement the construction from the text alone, in a fresh script under `h/checks/`
  (never reuse the author's code for the check). The author's code may be read afterwards to
  locate disagreements.
- Exact checks of the final object, for every n in the claimed range that is feasible:
  (a) the 2n numbers are exactly 1..2n, each once; (b) bases and exponents are assigned as the
  text says; (c) no overlap between families/runs/tiles; (d) both products equal, by exact
  big-integer evaluation for n ≤ ~400 and by exact prime-exponent bookkeeping (every base
  factorized) beyond; (e) every intermediate invariant the text asserts (column sums, defects,
  counts, inequalities) asserted literally, not only the end result.

## 2. Numerical falsification (adversarial)

- Sweep *all* n in a contiguous range around the claimed threshold n₀ (below and above), all
  residues mod 4, mod 8 and mod 16, and every n = 2^t − 1, 2^t, 2^t + 1, 3·2^t ± 1 up to the
  feasible limit (binary-digit boundaries are where doubling arguments break).
- For inductive claims Q(n) → Q(2n) ∧ Q(2n+1): run **long chains that mix both transitions**
  (e.g. follow the binary digits of random large n, and of n = 2^t − 1 = 111…1₂ which uses only
  N → 2N + 2), not just repeated doubling. Check that the *invariant*, not just the conclusion,
  holds at every node.
- Random and adversarial instances for every "for every configuration satisfying P" lemma:
  generate configurations that satisfy P minimally (smallest inventories, extreme proportions,
  tiles at the boundary of the allowed sizes) and test the claimed transition.
- Search for minimal counterexamples when anything fails; report the smallest one.

## 3. Typical failure modes (checklist)

1. **One generation of repairs mistaken for a closed invariant.** A repair works from N to 2N,
   but the configuration produced no longer satisfies the hypothesis used for the repair (e.g.
   the helper tiles were consumed, or column 1 lost the element of the right residue).
   Test: iterate the step ≥ 4 times from the *output* of the previous step, mixing transitions.
2. **Hidden case splits.** "Generic" argument plus unmentioned residues mod 4 / mod 8, small
   columns (L = 3, 4, 5), column 1, the top bit, n ≡ 1 (mod 4) (one base short), n ≡ 2 (one
   surplus cell). Count the cases actually needed and report the number.
3. **Computation presented as proof.** "Verified for all tested n" or "the solver always found
   a repair" used as a step. Allowed only as a finite base case with exact certificates, with
   the range stated; never for an infinite family.
4. **Conditional theorem advertised as unconditional.** A Lean theorem with hypotheses
   (`hslack`, `hcover`, a `Prop` parameter) whose instantiation is not proved.
5. **Counting by density.** "≈ N/16 columns of length 3" used where an exact integer statement
   is required (floors, ±1 errors at binary boundaries, parity of counts).
6. **Elegance by relocation.** The main argument is short because the hard part moved into a
   lemma ("there is always a tile exchange", "the inventory stays in the interior") whose proof
   is long, computational, or missing. Score the proof *with* that lemma's proof included.
7. **Translation invariance misapplied.** Defect independence holds for *zero-sum* groups only;
   single cells of column 1 and non-zero-sum pieces change torque when moved.
8. **Split map outside its domain.** S1 is a bijection only for N ≡ 0 (mod 8); for other N
   there are boundary elements (N ≡ 2: three extra images N/2, N, 2N+2; N ≡ 4: misses N/2+1,
   N+2; N ≡ 6: one extra 2N+2 — TESTED N ≤ 4000, `checks/foundations.py`).
9. **Residue conservation ignored.** Children inherit type: odd → odd, ≡ 2 (mod 4) → ≡ 2
   (mod 4). Every zero-sum group of odd length contains an element ≡ 2 (mod 4). Repairs that
   need an odd-length tile from a pool of odd numbers are impossible (see REVIEW_FINDINGS F2).
10. **Torque bookkeeping.** D₊ + D₋ = 4D only when both children keep the parent's internal
    order; flips, reorders, and column-1 singles break it. Check that the final 2-adic sum is
    zero by direct evaluation.
11. **Distinctness.** Children/identities may coincide for small parameters (x = y, overlapping
    dominoes, a tile using the same number twice).
12. **Small n.** A threshold n₀ must be stated, and the range below it covered by something
    named (certificates, or a separate argument).

## 4. Elegance review (scored separately from correctness)

- Score on the MISSION §3 table (weights 25/20/15/15/10/10/5), each criterion 0–10, with one
  sentence of justification per criterion; report the weighted total and the tier (S/A/B/C/D).
- Count: concepts a viewer must hold (definitions), identities to memorize, exceptional cases,
  parameters with magic constants, and the length of finite verification.
- The **three explanations** (MISSION §13): one paragraph (the reason it works), one page (the
  mechanism with a small worked example, every number checked by script), the complete
  explanation (every case and dependency). If the one-paragraph explanation needs the word
  "and then we check", the proof is not Tier A.
- The **seven questions**: can the audience anticipate each step; does each definition arrive
  when needed; can each operation be drawn; what must be memorized; which details hide a
  principle; could a viewer reconstruct it a week later; does it teach a reusable idea.
- Explicit check against failure mode 6: for every lemma, "is this lemma itself explainable?";
  the score is the minimum over the critical path, not the average.

## 5. Output

Verdict block at the top of the review:

```
Candidate:   <name>, <branch>@<hash>
Claim:       <statement with quantifiers>
Correctness: PAPER / TESTED (range) / gaps: …   (my independent assessment)
Elegance:    Tier ?, score ?/100 (table below)
Formal:      LEAN / partial / none
Blocking issues: …
Minimal reproductions: checks/<script> (command, expected output)
```

Then: dependency graph, re-derivation notes, falsification runs (ranges, commands, results),
the three explanations, the seven questions, and suggestions to the author.
