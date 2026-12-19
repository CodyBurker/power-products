# Independent audit — finite-range Lean certificates (`cert/finite-range`)

Audit date: 2026-12-06. Auditor: Hermes (independent of the generating agent).
Repo: `/home/cody/src/pp-certs`, branch `cert/finite-range`, HEAD `db43d0f` at audit start.
Method: adversarial. Nothing below is taken on trust from the generator or from the repo's own
scripts; the decoder, smooth table and arithmetic were re-implemented from the layout description.

## Bottom line

- **No mathematical soundness defect was found.** Every certificate I decoded independently
  satisfies both required properties (permutation of `1..2n`, equal products), all sampled
  theorems depend only on the three standard axioms, and every corruption I injected was rejected
  by the kernel.
- **The claimed contiguous range is under-reported, not over-reported.** The ledger says
  `M_lean = 1791`, but `Certs/Range1792_1792.lean` and `Certs/Range1793_1793.lean` are committed,
  compile, pass the axiom audit, and their certificates verify independently. The true contiguous
  Lean-certified range at audit time is **at least 1793**.
- **The aggregate theorem is broken.** `Certs/UpTo.lean` does not compile
  (`bad import 'Mathlib.Tactic.Omega'`), so `solution_of_le_1791` / `solution_of_le_1791_all` are
  not proven in the current tree. This is a build/integration defect, not a mathematical one: the
  per-block theorems it chains are fine.
- Because the Lake library globs `Certs.+`, the broken `UpTo.lean` also means
  `lake build PowerProductsCerts` fails as a whole.

## What was verified, and how

1. **Specification integrity.** `PowerProducts.lean` matches `SHA256SUMS` (`sha256sum -c` OK).
   `Solution` is the spec's structure; no shadowing definition exists in `Certs/`.
2. **No escape hatches.** Grep over `Certs/` for `axiom`, `unsafe`, `opaque`, `partial`,
   `implemented_by`, `@[extern]`, `native_decide`, `sorry`, `admit`, `skipKernelTC`: none found.
   Only `set_option maxHeartbeats` appears elsewhere in `PowerProducts/`.
3. **Smooth table.** Re-generated all 7-smooth numbers ≤ 20000 independently: 427 entries, exact
   match with `Certs/Decode.lean` (ordering included).
4. **Independent decoding.** A standalone Python decoder (own `readFields`, `readGadgets`,
   `readPairs`, run expansion, cube reconstruction) plus prime-factorisation comparison of both
   sides was run on **29 certificates**: all block boundaries (1001, 1010, 1100, 1101, …, 1791,
   1792, 1793) and 10 random values. Result: `perm=OK prod=OK` for all 29.
5. **Lean checking.** All eight range modules for 1001–1791 build (`lake build`, 3335 jobs).
   `#print axioms` on `certified_n_1011`, `certified_n_1791` and `solution_of_range_1793_1793`
   reports only `propext`, `Classical.choice`, `Quot.sound`.
   `Certs.Range1792_1792` and `Certs.Range1793_1793` also build.
6. **Tamper sensitivity.** Each of the following mutations of `Certs/N01500.lean` was rejected by
   Lean (error at the `decide` step or at elaboration):
   - duplicate integer (one base replaced by an existing base);
   - perturbed exponent (+1 in one repaired pair);
   - negative sign (`Solution (-1500)` — not representable in `Nat`);
   - malformed packed data (truncated hex literal, shifting all fields).
   This demonstrates the `decide +kernel` checks are not vacuous.

## Defects found (classified)

### Mathematical soundness

None found. The construction/decoding pipeline, as sampled, is sound. The only caveat is scope:
the audit covers the committed certificates up to 1793, not the whole intended 1001–8461.

### Build / integration

1. **`Certs/UpTo.lean` does not compile.** Line 2 is `import Mathlib.Tactic.Omega`; that module
   does not exist in the pinned toolchain (Lean 4.36.0), where `omega` is core. Consequently
   `solution_of_le_1791` and `solution_of_le_1791_all` are unavailable, and
   `lake build PowerProductsCerts` (globs `Certs.+`) fails.
2. **The sweep never rebuilds the aggregate.** Neither `scripts/cert_sweep.sh` nor
   `scripts/cert_parallel.sh` calls `scripts/make_upto.py`, nor builds/audits `Certs.UpTo` after a
   block. Even with the import fixed, the aggregate theorem would lag behind the per-block
   certificates indefinitely.
3. **Aggregation does not consult certification status.** `scripts/make_upto.py` selects blocks by
   the existence of `Certs/Range<lo>_<hi>.lean`. A range file is written whenever construction
   succeeds, even if the subsequent Lean check failed, so an unverified block can be chained into
   the aggregate (where it would fail to compile, but the failure is late and unattributed).
4. **Operational (memory).** CP-SAT memory per worker grows with n: at n ≈ 1800 a worker peaked at
   ~2.5 GB anonymous RSS. Three workers exceeded the 6 GiB service cap and were OOM-killed;
   two workers are currently running under an 8 GiB cap. At n ≈ 8000 a single worker may approach
   the cap.

### Reporting

5. **`M_lean` is understated by at least 2.** `data/cert_status.csv` stops at 1701–1791, yet
   `Range1792_1792` and `Range1793_1793` are committed, compile, and pass the axiom audit. The
   ledger and the actual Lean state disagree.
6. **The ledger keeps a superseded failure.** `data/cert_status.csv` contains
   `1001,1010,…,lean=0,FAILED` followed by `1001,1010,…,lean=1,ok`. `scripts/cert_status.py`
   deduplicates by taking the maximum, which hides the earlier failure instead of recording the
   correction explicitly.
7. **Historical dangling reference.** `Certs/Range1001_1010.lean` is referenced by the old ledger
   row but no longer exists (superseded by `Range1001_1100`). Coverage is intact, but the record is
   inconsistent.

## What I did not check

- A full `lake build` of all 812 certificate modules (sampled builds only; the broken `UpTo.lean`
  guarantees the library target fails anyway).
- Kernel replay with an independent kernel implementation (e.g. `leanchecker`); all Lean evidence
  comes from the pinned toolchain's own kernel.
- The truth of the Power Products conjecture itself, or the general theorem above n = 8461.
- The Python construction algorithm's internals beyond the fact that its emitted data decodes and
  verifies; a bug that produces valid-but-suboptimal certificates would not be visible here.
- Any certificate beyond n = 1793, and any block generated after this audit started.

## Reproduction

```bash
cd /home/cody/src/pp-certs
sha256sum -c <(grep ' PowerProducts.lean$' SHA256SUMS)
grep -rnE '\b(axiom|unsafe|opaque|implemented_by|native_decide|sorry|admit)\b|@\[extern' Certs/
lake build Certs.Range1001_1100 ... Certs.Range1701_1791
lake build Certs.UpTo                      # fails: bad import 'Mathlib.Tactic.Omega'
python3 /tmp/audit_verify.py Certs/N01011.lean Certs/N01500.lean Certs/N01791.lean
python3 scripts/cert_status.py             # reports 1791
```
