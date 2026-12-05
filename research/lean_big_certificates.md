# Lean certificates for large n from cube gadgets

_2026-12-05, branch `lean/cube-certificates`. Status: pipeline works; `certified_n_200` is
**PROVEN in Lean** (`PowerProducts/Certificates/Big/N0200.lean`, standard axioms only). Larger n
were compiled as scratch files (`research/scratch/big/`), each checked by the kernel._

## Method

`scripts/cube_lean.py N` reruns the cube construction of `scripts/cube_construct.py` for n = N
(new function `construct_parts`, which returns the base cubes, exponent cubes and the repaired
leftover separately; the CLI of `cube_construct.py` is unchanged). Each pair (base cube, exponent
cube) becomes a `CubeParams` record `⟨C, P0, P1, Q0, Q1, R0, R1, e, α, β, γ⟩`:

- bases: base cube t is `s(i,j)·k_l` with `s` 7-smooth and `k` 7-rough, so `R0, R1` are the
  7-rough parts of corners 0 and 4, `Q0 = gcd(a, au)`, `P0 = a/Q0`, `P1 = au/Q0`, `Q1 = av/P0`,
  `C = 1` (asserted: every corner equals `C·P_i·Q_j·R_l`);
- exponents: `e = ec[0]`, `α = ec[1]-ec[0]`, `β = ec[2]-ec[0]`, `γ = ec[4]-ec[0]` (asserted affine).

The assembled solution is checked by `scripts/verify.py` before the Lean file is written. The
emitted file (example: `PowerProducts/Certificates/Big/N0200.lean`) is

```lean
theorem certified_n_N : Nonempty (Solution N) :=
  ⟨{ lhs := cubesLhs cubes_n_N ++ repairLhs_n_N,
     rhs := cubesRhs cubes_n_N ++ repairRhs_n_N,
     valid := isPermOfRange_of_fastPermCheck (by decide +kernel),
     eqProd := prodPow_append_balanced (prodPow_cubesLhs_eq cubes_n_N) (by decide +kernel) }⟩
```

with support lemmas in `PowerProducts/CubeCert.lean`:

- `prodPow_cubesLhs_eq` (induction over the gadget list + `cube_balanced`): the gadget part is
  balanced **symbolically**; its products (≈ 7·10⁶ decimal digits at n = 2000) are never evaluated.
- The repaired leftover (≤ ~90 pairs, small bases, exponents ≤ 2n) is checked by `decide`
  (plain `decide` also works and is as fast here; `+kernel` skips the elaborator's evaluation).
- `fastPermCheck xs m := xs.length == m && bitsOf xs == (2^m - 1) <<< 1`, where
  `bitsOf xs = foldr (fun x acc => acc ||| 1 <<< x) 0`. The kernel evaluates `|||` and `<<<` on
  literals with GMP, so this is O(n) kernel steps, against O(n²) for the `isPermOfRange`
  definition (`List.range' 1 m).all (xs.contains ·)`). `isPermOfRange_of_fastPermCheck` proves
  soundness (bit k set ⇔ k ∈ xs, `testBit_bitsOf`).

No `native_decide`; `#print axioms certified_n_200` = `[propext, Classical.choice, Quot.sound]`.
Negative test: changing one exponent makes both kernel checks fail.

Note: the construction uses multi-threaded CP-SAT with time limits, so reruns for the same N can
give different (equally valid) certificates.

## Timings

`time lake env lean File.lean` (wall clock, machine shared with a background sweep). The baseline
(a file that only does `import PowerProducts.CubeCert`) takes **1.6–1.9 s**.

| n | gadgets | repaired pairs | file size | construction (Python) | `lake env lean` (2 runs) |
|---:|---:|---:|---:|---:|---:|
| 200 | 16 | 72 | 2.5 KB | 8 s | 1.8 s, 1.6 s |
| 600 | 64 | 88 | 5.2 KB | 23 s | 1.9 s, 2.3 s |
| 1000 | 114 | 88 | 7.9 KB | 64 s | 2.2 s, 2.2 s |
| 2000 | 248 | 16 | 14 KB | 39 s | 2.8 s, 2.7 s |
| 3400 | 423 | 16 | 23 KB | 51 s | 3.6 s, 3.8 s |
| 5000 | 623 | 16 | 34 KB | 81 s | 4.2 s, 4.3 s |
| 7500 | 935 | 20 | 51 KB | 150 s | 6.0 s, 6.0 s |
| 10000 | 1247 | 24 | 68 KB | 194 s (`--reserve 24`) | 7.5 s, 7.8 s |

Compile time is linear in n: about 1.6 s + 0.6 s per 1000 n. Nowhere near the 10-minute cutoff.

Construction limits (not Lean limits): n = 10000 with the default `--reserve 16` failed in the
repair (leftover 80); `--reserve 24` succeeded. n = 20000 (`--reserve 24`) was killed for lack of
memory (16 GB machine, shared) during the Python construction.

Comparison at n = 2000: replacing `valid` by the direct `by decide +kernel` on `isPermOfRange`
takes **81 s** instead of ~1 s (that run coincided with an out-of-memory kill on the shared
machine; memory use was not measured).

## Bottleneck

Profiled with `set_option profiler true`: elaboration is ~10 ms at every n; all the time is
kernel type checking, and almost all of it is the `fastPermCheck` evaluation (n = 2000: 1.0 s of
1.1 s; n = 10000: 4.85 s of 4.9 s). The repaired part (`decide` on ≤ 90 small pairs) is < 0.1 s and
the gadget part is a symbolic proof term (free). The permutation check is linear in n (≈ 0.25 ms
per list element: unfolding `flattenPairs`/`cubesLhs`, the structure projections and the
`OfNat`/`HOr`/`HShiftLeft` instances, then GMP arithmetic). The naive `by decide` on
`isPermOfRange` is quadratic and already takes 81 s at n = 2000.

Practical pitfall found on the way: a computable `def` with ~1250 gadgets (n = 10000) fails with
"maximum recursion depth" in code generation. The generator therefore emits `noncomputable def`
(the data is only reduced by the kernel) and splits long literals into `[...] ++ [...]` chunks of
256.

## Recommendation

- The Lean side is solved: any certificate the cube construction produces can be checked in
  seconds, linearly in n, with standard axioms only. The expensive step is the Python
  construction (CP-SAT packing + repair: minutes and GBs at n ≥ 10⁴), not Lean.
- `certified_n_200` is in the default build (`PowerProducts/Certificates/Big/N0200.lean`,
  imported by `PowerProducts/Certificates.lean`; `scripts/check.sh` total ≈ 7 s). Adding the other
  scratch files to the library would cost ≈ 30 s of build in total and is safe to do; they were
  kept in `research/scratch/big/` as requested. `scripts/generate_certificates.py` now keeps the
  `Big/` imports when it rewrites `Certificates.lean`.
- For the symbolic proof (all n ≥ n₀) the same pieces are reusable: `prodPow_cubesLhs_eq` handles
  any list of gadgets, and `isPermOfRange_of_fastPermCheck` is a general fast check. Covering a
  range of n by many concrete certificates is cheap (~2–8 s per n), so finite ranges up to the
  point where a symbolic argument takes over can be closed by brute force in Lean.
- If the permutation check ever matters: it could be made faster by giving the kernel literals
  directly (emit the flat list of bases/exponents as raw numerals, or prove the permutation per
  gadget), but at ≤ 5 s for n = 10000 this is not worth it now.
