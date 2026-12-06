# Final proof: the Power Products conjecture is Lean-certified

## 1. Statement

Erich Friedman, *Math Magic*, December 2000 (<https://erich-friedman.github.io/mathmagic/1200.html>):

> For every integer `n ≥ 3`, the integers `1, 2, …, 2n` can be partitioned into `n` ordered pairs
> `(aᵢ, bᵢ)` and split into two sides `lhs` and `rhs` such that
> `∏_{(a,b) ∈ lhs} a^b = ∏_{(c,d) ∈ rhs} c^d`.

Formal specification (`PowerProducts.lean`, unchanged since the import commit `64a9506`; its
SHA-256 is recorded in `SHA256SUMS` and checked by every check script):

```lean
structure Solution (n : Nat) where
  lhs : List (Nat × Nat)
  rhs : List (Nat × Nat)
  valid : isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true
  eqProd : prodPow lhs = prodPow rhs

def PowerProductConjecture : Prop :=
  ∀ n : Nat, n ≥ 3 → Nonempty (Solution n)
```

`valid` says the `2n` numbers occurring in the pairs are exactly `1..2n` (so there are `n` pairs),
`eqProd` says the two power products are equal.

## 2. The formal theorem

```lean
-- PowerProductsFinal.lean (Lake library `PowerProductsFinal`)
import Certs.UpTo
import PowerProducts.W1

namespace PowerProducts

theorem power_products_proven : PowerProductConjecture := by
  intro n hn
  by_cases h : n ≤ 5397
  · exact solution_of_le_5397 n hn h
  · exact power_products_ge_5398 n (by omega)
```

## 3. Components

| Range | Theorem | Where | Kind |
| --- | --- | --- | --- |
| 3 ≤ n ≤ 1000 | `solution_of_le_1000` | `PowerProducts/Certificates/` | one explicit kernel-checked certificate per `n` |
| 1001 ≤ n ≤ 5397 | `solution_of_range_…` (155 range theorems) | `Certs/N01001.lean` … `Certs/N05397.lean`, one file per `n` (4397 files) | one certificate per `n`, in two compact formats: cube-gadget (`Certs/Decode.lean`, `PowerProducts/CubeCert.lean`) for 1001–1793 and n = 2000, 2001, 2500, 3000 (797 files); square-design (`PowerProducts/Design.lean`) for the other 3600 values of n |
| 3 ≤ n ≤ 5397 | `solution_of_le_5397` | `Certs/UpTo.lean` | chain of 155 range theorems |
| n ≥ 5398 | `power_products_ge_5398` | `PowerProducts/W1.lean`, `PowerProducts/W1/*` | general construction |

**Certificates.** Each per-`n` file stores a solution in a compact form (gadget parameters and
packed integer literals). Lean decodes it, and the two `Solution` fields are proved by
`decide +kernel`: the permutation check (`fastPermCheck`, shown equivalent to `isPermOfRange`)
and the product equation (symbolically for the gadget part, by kernel evaluation for the rest).
The Python programs that *found* the solutions (`scripts/cube_construct.py`,
`scripts/w0_generate.py`, …) are not trusted and not needed: the witnesses are committed and the
kernel re-checks them.

**General theorem.** `power_products_ge_5398` composes:
* `power_products_ge_6698` (`PowerProducts/M4.lean`) for `n ≥ 6698` — the M3 construction
  (gap pairing, twinless bounds, ladder, windows, Lemma Z) strengthened with zero-sum quads;
* for `5398 ≤ n < 6698` the W1 construction (`PowerProducts/W1/`): layout `LayoutW 5398 10332 457`,
  the quad-aware twin count `TwinCountQ`, `ZSpecW twQ 221 105 93`, the pool ladder built from
  gap-1 pairs (`PoolLadder`, `ERun`), and a numeric (T) check.
All analytic bounds are proved in Lean; finite tables inside them are checked with
`decide +kernel`. `power_products_ge_8462` (M3) is kept as a regression baseline.

## 4. Coverage

`solution_of_le_5397 : ∀ n, 3 ≤ n → n ≤ 5397 → …` and
`power_products_ge_5398 : ∀ n, 5398 ≤ n → …`. For `n ≥ 3` either `n ≤ 5397` or `5398 ≤ n`;
the case split in `power_products_proven` is checked by Lean (`omega`). Inside the finite part,
`Certs/UpTo.lean` chains `solution_of_le_1000` with ranges `[1001,1100]`, …, `[5375,5397]`; each
step is a `by_cases` checked by Lean, and each range theorem does `interval_cases n` over its
certificates, so a missing `n` would be a compile error.

## 5. Axiom audit

Output of `scripts/check_final.sh` on the clean build (fresh clone of `5ba90de`):

```
== placeholder scan (4738 files)
== final theorem: type and transitive axioms
def PowerProducts.PowerProductConjecture : Prop :=
∀ n ≥ 3, Nonempty (Solution n)
power_products_proven : PowerProductConjecture
'PowerProducts.power_products_proven' depends on axioms: [propext, Classical.choice, Quot.sound]
ALL FINAL CHECKS PASSED: PowerProducts.power_products_proven : PowerProductConjecture
```

`#print axioms` is transitive: it covers every certificate, every range theorem and the whole
general proof used by `power_products_proven`. In particular `Lean.ofReduceBool` (the axiom behind
`native_decide`) and `sorryAx` do not occur. The placeholder scan covers `PowerProducts.lean`,
`PowerProductsFinal.lean`, `PowerProducts/**` and `Certs/**` (4738 files) and rejects `sorry`,
`admit`, `native_decide`, `axiom` declarations, `implemented_by` and `@[extern]`. The type check
elaborates `example : PowerProductConjecture := power_products_proven` against the unmodified
definition in `PowerProducts.lean`, whose SHA-256 is checked first.

All three check scripts were run on the same clean build:

| Script | What it checks | Result |
| --- | --- | --- |
| `scripts/check_final.sh` | spec checksum; `lake build PowerProductsFinal`; placeholder scan of all 4738 files; type and transitive axioms of `power_products_proven` | passed (17 s after the build) |
| `scripts/check.sh` | spec checksum; `lake build` (library `PowerProducts`); placeholder scan; `#print axioms` for every theorem of the library (1886) | passed; every theorem uses a subset of the three axioms |
| `scripts/check_certs.sh` | spec checksum; `lake build PowerProductsCerts` (every module in `Certs/`, including 4 range files and the certificates for n = 6000 and 10000 that the chain does not use); placeholder scan; `#print axioms` for every theorem in `Certs/` (4714) | passed; all 4714 report `[propext, Classical.choice, Quot.sound]` |

## 6. Reproduction

```bash
git clone https://github.com/CodyBurker/power-products && cd power-products
git checkout 5ba90de    # the audited source; later master commits change only Markdown files
# install elan (https://github.com/leanprover/elan); lean-toolchain pins leanprover/lean4:v4.36.0
lake exe cache get                 # prebuilt Mathlib v4.36.0; never build Mathlib from source
lake build PowerProductsFinal      # builds the final theorem and every dependency
scripts/check_final.sh             # spec checksum, build, placeholder scan, type + axiom audit
```

Optional: `scripts/check.sh` (main library, all theorems audited) and `scripts/check_certs.sh`
(every module in `Certs/`, including four stray range files not used by the chain).
No Python, CP-SAT, network service other than the Mathlib cache, or uncommitted file is needed.

## 7. Audited source

The clean build and all checks were run on commit
**`5ba90de99272a46cda2526eed2bd0d7b86639a17`** (branch `integrate/final`), obtained by a fresh
`git clone` from GitHub. It is master `825cfca` (general theorem) merged with `cert/finite-range`
`68e38cf` (certificates), plus the final module and two name-clash fixes. The commits that follow
it on master change only `README.md`, `PROGRESS.md`, `RESEARCH_LOG.md` and `FINAL_PROOF.md`;
`git diff --stat 5ba90de master -- '*.lean' lakefile.toml lake-manifest.json lean-toolchain`
is empty.

## 8. Versions and resources

* Lean **4.36.0** (`lean-toolchain`: `leanprover/lean4:v4.36.0`), Lake 5.0.0.
* Mathlib tag **`v4.36.0`**, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`).
* Clean build measured on a 4-core, 15 GB Linux container, fresh clone of `5ba90de`:
  * `lake exe cache get`: 63 s (downloads/decompresses prebuilt Mathlib, about 7 GB);
  * `lake build PowerProductsFinal`: **7872 s (2 h 11 min) wall**, 27 710 jobs, Lake running
    4 Lean processes in parallel; build output `.lake/build` 4.8 GB;
  * `scripts/check_final.sh` afterwards: 17 s.
* Memory: peak system memory in use 9.9 GB during the build. Resident sizes of single Lean
  processes reach 8.8 GB, most of it shared memory-mapped `.olean` files. Each certificate
  module needs about 2–3 GB. Use a machine with **16 GB RAM**. With less, build the certificate
  modules in smaller groups, e.g. `lake build Certs.Range1001_1100`, then the next range, which
  Lake resumes incrementally, then `lake build PowerProductsFinal`.
* The build is resumable: interrupting `lake build` and starting it again rebuilds only what is
  missing.

## 9. Formal proof vs. research

The proof consists of the Lean code compiled by `lake build PowerProductsFinal`: the specification
`PowerProducts.lean`, the modules of `PowerProducts/` and `Certs/` that the final theorem imports,
and `PowerProductsFinal.lean`. Everything under `research/`,
`data/`, `scripts/` (generators), the `exp/*`, `m4/*`, `w0/*` branches and the Markdown write-ups
is the research that led to it: unverified, sometimes superseded, and not part of the proof.
