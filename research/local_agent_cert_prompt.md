# Prompt for a background agent: Lean certificates for the finite range (written 2026-12-05)

Copy everything below the line to the agent.

---

You are working in the repository CodyBurker/power-products (Lean 4 + Python; Erich Friedman's
Power Products conjecture: for every n ≥ 3, split 1..2n into n pairs (a, b) on two sides with equal
∏ a^b). Read `AGENTS.md`, `CHARTER.md` and `PROGRESS.md` first and follow them.

## Where the project stands

- Lean proves `Nonempty (Solution n)` for 3 ≤ n ≤ 1000 (`solution_of_le_1000`,
  `PowerProducts/Certificates/Range.lean`, one kernel-checked certificate per n) and for
  n ≥ 2⁵⁶ + 42000 (`power_products_ge`, `PowerProducts/Large.lean`).
- Another agent is lowering the general theorem's threshold. Whatever it reaches, the range from
  1001 up to roughly 10 000 will need per-n certificates. That is your job.

## Your task

Extend the Lean-certified range upward from n = 1001, working in ascending order, towards
n = 10 000. Do not go beyond 10 000 without being told; the upper end may move.

Existing pipeline (read these before changing anything):
- `scripts/cube_construct.py` builds a solution for a given n (cube gadgets plus a small CP-SAT
  repair); `scripts/sweep_and_push.sh "<n values>"` runs it and stores
  `data/cube_solutions/n<NNNNN>.json.gz`; `scripts/verify.py` checks a solution exactly.
- `scripts/cube_lean.py N` emits a compact Lean certificate (gadget parameters, the gadget part
  proved symbolically by `prodPow_cubesLhs_eq`, permutation by `fastPermCheck`; see
  `research/lean_big_certificates.md` and `PowerProducts/CubeCert.lean`). Measured cost: about
  1.6 s + 0.6 s per 1000 n of kernel time and about 7 bytes of Lean source per unit of n, per
  certificate. `scripts/stored_lean.py` is the older full-list format used up to 1000.
- Projected totals for 1001..10 000 in the current format: about 8 CPU-hours and about 350 MB of
  Lean source. The CPU time is acceptable. The size is not acceptable for git.

### Step 1 (gate, do this first and report before mass production)

Design and measure a compact, resumable layout:
1. **Size.** Bring the stored data to roughly ≤ 100 MB in total for 1001..10 000, for example by
   having Lean recompute what is deterministic (bases from the gadget parameters), delta or
   run-length encoding of regular gadget families, or packing parameters into big literals.
   Measure bytes per n and kernel seconds per n at n = 1500, 3000, 6000, 10 000.
2. **Separate build target.** Put the new certificate modules in their own Lake library
   (for example `PowerProductsCerts`, directory `Certs/`), not under the `PowerProducts` glob, so
   that `scripts/check.sh` stays fast. Add `scripts/check_certs.sh` that builds that library and
   applies the same rules as `scripts/check.sh` to it: no `sorry`, `admit`, `native_decide`,
   `axiom`, `implemented_by`, `@[extern]`, and `#print axioms` showing only `propext`,
   `Classical.choice`, `Quot.sound`. `decide +kernel` is allowed.
3. **Range theorems in chunks.** One theorem per block of n, for example
   `solution_of_range_1001_1100 : ∀ n, 1001 ≤ n → n ≤ 1100 → Nonempty (Solution n)`, and a top-level
   `solution_of_le_<M>` for the largest M with no gap. A block that fails must not block the others.
4. Write the design, the measurements and the projected totals to `research/cert_range.md`.

### Step 2 (after the gate)

Produce certificates in ascending order, committing and pushing after every block. Record
progress (highest contiguous M, failures, time and size per block) in `research/cert_range.md`.
If the construction fails for some n, record it and continue; retry those separately
(`scripts/retry_failed.sh`).

## Rules specific to this task

- Never edit `PowerProducts.lean`. Lean must check everything; Python only generates.
- Work on the branch `cert/finite-range`. Push after every commit. Do not push to `master` and do
  not open a pull request; the supervising agent merges at milestones.
- Touch only: `Certs/` (new), `data/`, `scripts/` (new files, or backward-compatible changes to
  the certificate scripts), `lakefile*` (adding the new library only), `research/cert_range.md`.
  Do not edit `PROGRESS.md`, `RESEARCH_LOG.md` or anything under `PowerProducts/`; another agent is
  changing those. If you need a new support lemma, put it in `Certs/` and say so in
  `research/cert_range.md`.
- Never let Lake rebuild Mathlib (`lake exe cache get` first). Run long builds so that a crash
  leaves finished blocks committed.
- State results exactly: "certified" only for what the kernel has checked in the new library.
