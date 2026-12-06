# Certificates for the finite range 1001 .. 10000

_2026-12-06, branch `cert/finite-range`. Status: Step 1 (gate) design + measurements;
per-n certificates being produced in blocks._

Update 2026-12-06 (after host reboot): the first check run exposed two build defects that the
previous session had not seen, both now fixed and `scripts/check_certs.sh` passes end to end
(`ALL CERT CHECKS PASSED`, three certificates audited, 17.6 s wall):

* `lakefile.toml` had `globs = ["Certs", "Certs.+"]`, so Lake looked for a root module
  `Certs.lean` and failed.  It is now `globs = ["Certs.+"]` (no root module exists).
* `Certs/N10000.lean` was emitted as a computable `def` depending on the `noncomputable`
  `packedCubes`, and code generation rejected it.  The generator now emits
  `noncomputable def cubes_n_N`, and `N10000.lean` was rewritten in that form (one-word change
  of the existing artifact; new files get it from the generator).
* This Lake version has no `-j` flag (`lake build -j2` → "unknown short option"); builds use
  the default scheduler.  With Mathlib cached, the whole `PowerProductsCerts` build is 15–25 s.


This file records the compact layout, the separate build target, the measured size and kernel
cost, and the progress of the block production. `PowerProducts.lean` is untouched; every result
marked **certified** below has been checked by the Lean kernel in the `Certs` library.

## 1. Compact certificate layout

The format is produced by `scripts/cube_pack.py` and decoded by `Certs/Decode.lean`.  It stores
only what the cube construction actually chooses; everything deterministic is recomputed by Lean.

Per certificate `n` (written `Certs/N<nnnnn>.lean`):

* **Gadgets.**  One cube gadget is `(a, au, av, avv, k1, k2, e, alpha, beta, gamma)` with
  `a*avv = au*av` and bases `a*k_l, au*k_l, av*k_l, avv*k_l` (`l = 0,1`).  Instead of the 11
  `CubeParams` fields we store six small fields:
  `ia` = index of `a` in the sorted 7-smooth table, `d1 = iau - ia`, `d2 = iav - ia`,
  `alpha`, `beta - alpha - 1`, `gamma - beta - 1`.
  `P0, P1, Q0, Q1` are recomputed by
  `Q0 = gcd a au`, `P0 = a/Q0`, `P1 = au/Q0`, `Q1 = av/P0`; `avv` follows.
* **Rough columns.**  `k1, k2` are consecutive 7-rough numbers, two per run of gadgets
  (`base_cubes` pairs adjacent rough columns).  Only the run lengths are stored; Lean starts at
  11 and advances with `nextRough` (a bounded search, gaps at most 10).
* **Exponents.**  `e` values are strictly increasing; store `e_0` and the deltas.
* **Repaired leftover.**  At most ~90 pairs, stored as `(base, exponent)` values.
* **Packing.**  All fields are bit-packed least-significant-first into big `Nat` literals written
  in hexadecimal.  Widths are per certificate (so a small `n` does not pay for a large one) and
  are written as decimal arguments.  The R runs cost ~1 bit/gadget; the gadget fields are
  `3*8 + 8 + 3*9 ≈ 62` bits/gadget at `n = 10000`.

The decoded data is not trusted.  The theorem is the same shape as the existing
`certified_n_*` certificates:

```lean
theorem certified_n_N : Nonempty (Solution N) :=
  ⟨{ lhs := cubesLhs cubes_n_N ++ repairLhs_n_N,
     rhs := cubesRhs cubes_n_N ++ repairRhs_n_N,
     valid := isPermOfRange_of_fastPermCheck (by decide +kernel),
     eqProd := prodPow_append_balanced (prodPow_cubesLhs_eq cubes_n_N)
                (by decide +kernel) }⟩
```

The gadget identity is still proved symbolically by `prodPow_cubesLhs_eq` (no huge products are
evaluated); the repaired part is checked by `decide +kernel`.  The generator independently
reconstructs the packed data in Python and runs `scripts/verify.check` before writing a file.

## 2. Separate build target

`lakefile.toml` gains one library:

```toml
[[lean_lib]]
name = "PowerProductsCerts"
globs = ["Certs", "Certs.+"]
```

`lake build` (default target `PowerProducts`) and `scripts/check.sh` are unchanged and stay fast.
`scripts/check_certs.sh [MODULE ...]` builds the certificate library and applies the same rules
as `scripts/check.sh`: no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`,
`@[extern]`; `#print axioms` must show only `propext`, `Classical.choice`, `Quot.sound`.
`decide +kernel` is allowed.  New support definitions (the decoder) live in `Certs/Decode.lean`;
no new support lemmas were needed in `PowerProducts/`.

## 3. Measurements (Step 1 gate)

Source size of the emitted module, and kernel cost of `lake env lean Certs/N<nnnnn>.lean` after
`lake build PowerProductsCerts` (so the oleans of `Certs/Decode` and `PowerProducts.CubeCert`
exist; `/usr/bin/time -f '%U %S %e %M'`, cold source, warm oleans).  **user** is the
kernel/elaboration work; `wall` is inflated by the shared machine.  maxRSS is about 1.9 GB at
n = 1500 and 2.9 GB at n = 10000.

| n | gadgets | runs | repaired | source bytes | bytes/unit n | wall | user | maxRSS |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1000 | 114 | 37 | 49+39 | 2 688 | 2.69 | 2:37¹ | 0.94 s¹ | — |
| 1500 | 183 | 57 | 18+18 | 3 389 | 2.26 | 3.93 s | 2.88 s | 1.9 GB |
| 3000 | 373 | 102 | 9+7 | 5 889 | 1.96 | 4.95 s | 3.86 s | 2.1 GB |
| 6000 | 748 | 178 | 9+7 | 11 020 | 1.84 | 7.73 s | 6.47 s | 2.4 GB |
| 10000 | 1247 | 276 | 13+11 | 17 981 | 1.80 | 12.00 s | 10.35 s | 2.9 GB |

¹ n = 1000 was a scratch measurement under heavy load; its `wall` is not comparable.  The four
timed rows above were taken on an otherwise idle machine.

At `n = 1000` the old full-list format cost 7.9 KB (7.9 B/unit); the compact format is 2.26 B/unit
at n = 1500 and 1.80 B/unit at n = 10000.  All five modules compile and
`#print axioms certified_n_*` gives `[propext, Classical.choice, Quot.sound]`;
`scripts/check_certs.sh` passes on the four new ones.

**Projected total for 1001 .. 10000.**  Least-squares fit of the four measured sizes:
`bytes ≈ 1.719·n + 762`.  Summing over `n = 1001..10000` (Σn = 49 504 500) gives
**≈ 92 MB**, plus ~2–3 MB of decoder/range modules: below the 100 MB gate, but with only ~8 %
headroom.  The old format projected to ~350 MB.

**Kernel time projection.**  Fit `user ≈ 1.34 s + 0.89 s per 1000 n`; summing gives
**≈ 15.6 CPU-hours** for the 9000 certificates (the earlier 8 h estimate was optimistic by
about 2×).  Peak memory is < 3 GB per certificate.  The Python construction dominates the
wall-clock cost anyway.

## 4. Range theorems in blocks

For each block `[lo, hi]` (100 values) a module `Certs/Range<lo>_<hi>.lean` imports the
individual certificates and proves

```lean
theorem solution_of_range_<lo>_<hi> :
    ∀ n, lo ≤ n → n ≤ hi → Nonempty (Solution n)
```

by `interval_cases n` and the corresponding `certified_n_*`.  `Certs/UpTo.lean` chains the
blocks that are complete and contiguous into `solution_of_le_<M>` for the largest gap-free `M`.
A missing or failed block only removes its own range from the chain; all other blocks remain
independently certified.

## 4b. Recovery from stored solutions (n = 1001..1791)

`data/cube_solutions/n<NNNNN>.json.gz` already held Python-verified solutions for every
n = 1001..1791 (and spot values up to 3400), generated by the same construction, but only the
final pair lists were kept.  `scripts/extract_stored.py` recovers the cube structure from those
lists:

* split each base `b` as `b = s·k` with `s` 7-smooth and `k` 7-rough; the repaired leftover is
  exactly the set of pairs with `k = 1` (the construction's smooth `keep` reserve), all other
  bases sit in rough columns;
* columns are consecutive 7-rough pairs from 11 upward and both columns of a pair carry the same
  multiset of smooth parts; each group of four is a parallelogram `a·auv = au·av` (found by
  deterministic backtracking);
* the exponent multiset is split by the construction's own `exponent_cubes` greedy, which covers
  it exactly.

Cube pairs and the repaired leftover are then re-assembled and checked with
`scripts/verify.check` (through `scripts/cube_pack.emit`).  Success rate: **791 / 791**, at about
0.3 s per n, against 40–200 s per n for a fresh CP-SAT construction.  `scripts/extract_blocks.sh`
does the recovery per block; `scripts/verify_certs_seq.sh` checks each module one at a time
(`lake build` in this Lake version has no `-j` flag, and the default parallelism would run ~10
Lean processes of 2–3 GB each on a 9 GB machine).

The extracted certificates have a larger repaired part than fresh ones (up to ~180 pairs instead
of ~40), because the stored runs hit the exponent-cube shortage; `decide +kernel` on that part is
still fast (≈1 s per certificate).

Experiment recorded as a dead end: lowering the CP-SAT packing budget (`PACK_TIME=1`) makes the
base side too short (n = 2500: 310 cubes, 2402 leftover) and the repair model grows to 4 GB and
fails; the 10 s packing budget is needed.  The persistent packing cache
(`data/packing_cache.sqlite`, git-ignored) only helps within and across adjacent n.

## 5. Progress log

_Appended as blocks are produced; each entry is committed with the block._

* 2026-12-06: Step 1 gate: decoder, `scripts/cube_pack.py`, separate library,
  `scripts/check_certs.sh`; compact certificates for 1000 (scratch check), 1500, 3000, 10000
  generated and Python-verified.  Highest contiguously certified `M`: 1000 (inherited).
* 2026-12-06: gate closed: `N06000` added; all four anchor certificates (1500, 3000, 6000,
  10000) built in `PowerProductsCerts` and audited (standard axioms only).  Measured 1.80–2.26
  B/unit of n and ≈ 1.3 s + 0.89 s/1000 n of kernel user time; projection ≈ 92 MB and
  ≈ 15.6 CPU-hours for the full range.  `scripts/check_certs.sh` passes in ~4 s.
* 2026-12-06 01:44–01:52Z: blocks 1001..1100, 1101..1200, …, 1601..1700 and 1701..1791
  (certificates generated earlier from stored solutions) recovered and **Lean-certified**.  The
  earlier "kernel check failed" entries were caused by the range modules missing
  `import Mathlib.Tactic.IntervalCases`, not by bad certificates; every block now builds and
  passes `scripts/check_certs.sh` (standard axioms only).  `Certs/UpTo.lean`
  (`scripts/make_upto.py`) chains them to `solution_of_le_1791`.
- Highest contiguous **Lean-certified** n: **1791**
- Highest contiguous Python-verified n: **1791**
- Blocks recorded: 9, all Lean-certified; construction failures: 0
- Build note: the certificate modules must be built one at a time.  One Lean process peaks at
  ~1.9 GB and this host has 9 GB, while `lake build` parallelises over all cores (Lake 5.0.0 has
  no `-j`); `scripts/cert_sweep.sh` therefore pre-builds the block's `Certs.N*` modules
  sequentially before the range theorem.
- `data/packing_cache.sqlite` had been committed by accident; it is removed from the index
  (`*.sqlite` is git-ignored) and is not part of the certificate record.

## Verification policy (supervisor, binding)

- The sweep runs with Lean checking ON (`scripts/cert_sweep.sh` defaults to it). Each block is
  `lake build`-ed and passed through `scripts/check_certs.sh` (placeholder scan + axiom audit)
  BEFORE it is recorded as certified. `--no-check` is only for throwaway generation.
- `data/cert_status.csv` records every block: generated count, construction failures, whether the
  kernel accepted it, the audit result, and timing.
- `scripts/cert_status.py` reports the highest contiguous **Lean-certified** n separately from the
  highest contiguous **Python-verified** n. Never conflate them in prose or commit messages.
- Axiom audit runs per block, so verification is never deferred to the end; a failing block is
  recorded as unverified and does not advance the Lean range.
- Build artifacts, caches and temporary databases are git-ignored (`.lake/`, `*.olean`, `*.ilean`,
  `*.c`, `*.o`, `__pycache__/`, `.venv/`, `*.db`, `*.sqlite*`).

* Block 1001..1100: lean-certified. Highest contiguous Lean-certified n = 1100 (01:44Z)

* Block 1101..1200: lean-certified. Highest contiguous Lean-certified n = 1200 (01:45Z)

* Block 1201..1300: lean-certified. Highest contiguous Lean-certified n = 1300 (01:46Z)

* Block 1001..1100: recovered from stored solutions, kernel-checked individually and as `solution_of_range_1001_1100`, 235s.

* Block 1301..1400: lean-certified. Highest contiguous Lean-certified n = 1400 (01:47Z)

* Block 1401..1500: lean-certified. Highest contiguous Lean-certified n = 1500 (01:48Z)

* Block 1501..1600: lean-certified. Highest contiguous Lean-certified n = 1600 (01:49Z)

* Block 1601..1700: lean-certified. Highest contiguous Lean-certified n = 1700 (01:50Z)

* Block 1101..1200: recovered from stored solutions, kernel-checked individually and as `solution_of_range_1101_1200`, 278s.

* Batch 1794..1818: Lean-certified, aggregate ok, M_lean=1791 (05:23Z)

* Batch 2700..2724: Lean-certified, aggregate ok, M_lean=1791 (05:23Z)

* Batch 3600..3624: Lean-certified, aggregate ok, M_lean=1791 (05:23Z)

* Batch 2725..2749: Lean-certified, aggregate ok, M_lean=1843 (05:30Z)

* Batch 1819..1843: Lean-certified, aggregate ok, M_lean=1843 (05:30Z)

* Batch 4500..4524: Lean-certified, aggregate ok, M_lean=1868 (05:34Z)

* Batch 3625..3649: Lean-certified, aggregate ok, M_lean=1868 (05:34Z)

* Batch 1844..1868: Lean-certified, aggregate ok, M_lean=1868 (05:34Z)

* Batch 2750..2774: Lean-certified, aggregate ok, M_lean=1893 (05:37Z)

* Batch 1869..1893: Lean-certified, aggregate ok, M_lean=1893 (05:37Z)

* Batch 3650..3674: Lean-certified, aggregate ok, M_lean=1918 (05:40Z)

* Batch 1894..1918: Lean-certified, aggregate ok, M_lean=1918 (05:41Z)

* Batch 2775..2799: Lean-certified, aggregate ok, M_lean=1943 (05:44Z)

* Batch 1919..1943: Lean-certified, aggregate ok, M_lean=1943 (05:44Z)

* Batch 3675..3699: Lean-certified, aggregate ok, M_lean=1968 (05:47Z)

* Batch 1944..1968: Lean-certified, aggregate ok, M_lean=1968 (05:47Z)

* Batch 2800..2824: Lean-certified, aggregate ok, M_lean=1993 (05:50Z)

* Batch 1969..1993: Lean-certified, aggregate ok, M_lean=1993 (05:50Z)

* Batch 1994..2018: Lean-certified, aggregate ok, M_lean=2018 (05:52Z)

* Batch 2825..2849: Lean-certified, aggregate ok, M_lean=2018 (05:55Z)

* Batch 3700..3724: Lean-certified, aggregate ok, M_lean=2018 (05:55Z)

* Batch 2019..2043: Lean-certified, aggregate ok, M_lean=2043 (05:56Z)

* Batch 2850..2874: Lean-certified, aggregate ok, M_lean=2068 (05:58Z)

* Batch 2044..2068: Lean-certified, aggregate ok, M_lean=2068 (05:58Z)

* Batch 3725..3749: Lean-certified, aggregate ok, M_lean=2093 (06:01Z)

* Batch 2069..2093: Lean-certified, aggregate ok, M_lean=2093 (06:01Z)

* Batch 2875..2899: Lean-certified, aggregate FAILED, M_lean=2093 (06:03Z)

* Batch 2094..2118: Lean-certified, aggregate ok, M_lean=2118 (06:04Z)

* Batch 3750..3774: Lean-certified, aggregate ok, M_lean=2118 (06:06Z)

* Batch 2900..2924: Lean-certified, aggregate ok, M_lean=2143 (06:07Z)

* Batch 2119..2143: Lean-certified, aggregate ok, M_lean=2143 (06:07Z)

* Batch 3775..3799: Lean-certified, aggregate ok, M_lean=2168 (06:10Z)

* Batch 2144..2168: Lean-certified, aggregate ok, M_lean=2168 (06:10Z)

* Batch 2925..2949: Lean-certified, aggregate ok, M_lean=2193 (06:12Z)

* Batch 2169..2193: Lean-certified, aggregate ok, M_lean=2193 (06:13Z)

* Batch 3800..3824: Lean-certified, aggregate FAILED, M_lean=2193 (06:15Z)

* Batch 2194..2218: Lean-certified, aggregate ok, M_lean=2218 (06:16Z)

* Batch 2950..2974: Lean-certified, aggregate ok, M_lean=2243 (06:18Z)

* Batch 2219..2243: Lean-certified, aggregate ok, M_lean=2243 (06:18Z)

* Batch 3825..3849: Lean-certified, aggregate ok, M_lean=2243 (06:21Z)

* Batch 2244..2268: Lean-certified, aggregate ok, M_lean=2268 (06:21Z)

* Batch 3850..3874: Lean-certified, aggregate ok, M_lean=2318 (06:27Z)

* Batch 2294..2318: Lean-certified, aggregate ok, M_lean=2318 (06:27Z)

* Batch 3000..3024: Lean-certified, aggregate ok, M_lean=2343 (06:29Z)

* Batch 2319..2343: Lean-certified, aggregate ok, M_lean=2343 (06:29Z)

* Batch 2344..2368: Lean-certified, aggregate ok, M_lean=2368 (06:32Z)

* Batch 3025..3049: Lean-certified, aggregate ok, M_lean=2368 (06:34Z)

* Batch 3875..3899: Lean-certified, aggregate ok, M_lean=2368 (06:34Z)

* Batch 4525..4549: Lean-certified, aggregate ok, M_lean=2393 (06:35Z)

* Batch 2369..2393: Lean-certified, aggregate ok, M_lean=2393 (06:35Z)

* Batch 3050..3074: Lean-certified, aggregate ok, M_lean=2393 (06:38Z)

* Batch 3900..3924: Lean-certified, aggregate ok, M_lean=2418 (06:38Z)

* Batch 2394..2418: Lean-certified, aggregate ok, M_lean=2418 (06:39Z)

* Batch 3075..3099: Lean-certified, aggregate ok, M_lean=2443 (06:42Z)

* Batch 2419..2443: Lean-certified, aggregate ok, M_lean=2443 (06:42Z)

* Batch 3925..3949: Lean-certified, aggregate ok, M_lean=2468 (06:45Z)

* Batch 2444..2468: Lean-certified, aggregate ok, M_lean=2468 (06:46Z)

* Batch 3100..3124: Lean-certified, aggregate ok, M_lean=2468 (06:48Z)

* Batch 2469..2493: Lean-certified, aggregate ok, M_lean=2493 (06:48Z)

* Batch 3950..3974: Lean-certified, aggregate ok, M_lean=2493 (06:51Z)

* Batch 2494..2518: Lean-certified, aggregate ok, M_lean=2518 (06:51Z)

* Batch 3125..3149: Lean-certified, aggregate ok, M_lean=2543 (06:54Z)

* Batch 2519..2543: Lean-certified, aggregate ok, M_lean=2543 (06:54Z)

* Batch 2544..2568: Lean-certified, aggregate ok, M_lean=2568 (06:56Z)

* Batch 3150..3174: Lean-certified, aggregate ok, M_lean=2568 (06:59Z)

* Batch 4550..4574: Lean-certified, aggregate ok, M_lean=2593 (06:59Z)

* Batch 2569..2593: Lean-certified, aggregate ok, M_lean=2593 (06:59Z)

* Batch 3975..3999: Lean-certified, aggregate ok, M_lean=2593 (07:02Z)

* Batch 3175..3199: Lean-certified, aggregate ok, M_lean=2618 (07:02Z)

* Batch 2594..2618: Lean-certified, aggregate ok, M_lean=2618 (07:03Z)

* Batch 2619..2643: Lean-certified, aggregate ok, M_lean=2643 (07:04Z)

* Batch 3200..3224: Lean-certified, aggregate ok, M_lean=2668 (07:08Z)

* Batch 2644..2668: Lean-certified, aggregate ok, M_lean=2668 (07:08Z)

* Batch 3225..3249: Lean-certified, aggregate ok, M_lean=2693 (07:13Z)

* Batch 2669..2693: Lean-certified, aggregate ok, M_lean=2693 (07:13Z)

* Batch 2694..2699: Lean-certified, aggregate ok, M_lean=3274 (07:16Z)

* Batch 3250..3274: Lean-certified, aggregate ok, M_lean=3274 (07:17Z)

* Batch 3275..3299: Lean-certified, aggregate ok, M_lean=3299 (07:20Z)

* Batch 3300..3324: Lean-certified, aggregate ok, M_lean=3324 (07:27Z)

* Batch 4025..4049: Lean-certified, aggregate ok, M_lean=3324 (07:28Z)

* Batch 3325..3349: Lean-certified, aggregate ok, M_lean=3349 (07:30Z)

* Batch 4575..4599: Lean-certified, aggregate ok, M_lean=3349 (07:33Z)

* Batch 4050..4074: Lean-certified, aggregate ok, M_lean=3374 (07:33Z)

* Batch 3350..3374: Lean-certified, aggregate ok, M_lean=3374 (07:33Z)

* Batch 3375..3399: Lean-certified, aggregate ok, M_lean=3399 (07:35Z)

* Batch 4075..4099: Lean-certified, aggregate ok, M_lean=3424 (07:39Z)

* Batch 3400..3424: Lean-certified, aggregate ok, M_lean=3424 (07:39Z)

* Batch 4600..4624: Lean-certified, aggregate ok, M_lean=3449 (07:43Z)

* Batch 3425..3449: Lean-certified, aggregate ok, M_lean=3449 (07:43Z)

* Batch 3450..3474: Lean-certified, aggregate ok, M_lean=3474 (07:48Z)

* Batch 4125..4149: Lean-certified, aggregate ok, M_lean=3499 (07:52Z)

* Batch 3475..3499: Lean-certified, aggregate ok, M_lean=3499 (07:52Z)

* Batch 3500..3524: Lean-certified, aggregate ok, M_lean=3524 (07:55Z)

* Batch 3525..3549: Lean-certified, aggregate ok, M_lean=3549 (07:58Z)

* Batch 3550..3574: Lean-certified, aggregate ok, M_lean=3574 (08:02Z)

* Batch 4150..4174: Lean-certified, aggregate ok, M_lean=3574 (08:03Z)

* Batch 4625..4649: Lean-certified, aggregate FAILED, M_lean=3599 (08:10Z)

* Batch 4175..4199: Lean-certified, aggregate ok, M_lean=3599 (08:11Z)

* Batch 4650..4674: Lean-certified, aggregate ok, M_lean=3599 (08:17Z)

* Batch 4200..4224: Lean-certified, aggregate ok, M_lean=3599 (08:17Z)

* Batch 4225..4249: Lean-certified, aggregate ok, M_lean=3599 (08:20Z)

* Batch 4675..4699: Lean-certified, aggregate ok, M_lean=3599 (08:24Z)

* Batch 4250..4274: Lean-certified, aggregate ok, M_lean=3599 (08:24Z)

* Batch 4275..4299: Lean-certified, aggregate ok, M_lean=3599 (08:27Z)

* Batch 4700..4724: Lean-certified, aggregate ok, M_lean=3599 (08:29Z)

* Batch 4300..4324: Lean-certified, aggregate ok, M_lean=3599 (08:30Z)

* Batch 4725..4749: Lean-certified, aggregate ok, M_lean=3599 (08:34Z)

* Batch 4325..4349: Lean-certified, aggregate ok, M_lean=3599 (08:34Z)

* Batch 4350..4374: Lean-certified, aggregate ok, M_lean=3599 (08:37Z)

* Batch 4750..4774: Lean-certified, aggregate ok, M_lean=3599 (08:38Z)

* Batch 4375..4399: Lean-certified, aggregate ok, M_lean=3599 (08:40Z)

* Batch 4775..4799: Lean-certified, aggregate ok, M_lean=3599 (08:41Z)

* Batch 4400..4424: Lean-certified, aggregate ok, M_lean=3599 (08:44Z)

* Batch 4800..4824: Lean-certified, aggregate ok, M_lean=3599 (08:45Z)

* Batch 4425..4449: Lean-certified, aggregate ok, M_lean=3599 (08:48Z)

* Batch 4825..4849: Lean-certified, aggregate ok, M_lean=3599 (08:49Z)

* Batch 4450..4474: Lean-certified, aggregate ok, M_lean=3599 (08:51Z)

* Batch 4850..4874: Lean-certified, aggregate ok, M_lean=3599 (08:53Z)

* Batch 4475..4499: Lean-certified, aggregate ok, M_lean=3599 (08:54Z)

* Batch 4875..4899: Lean-certified, aggregate ok, M_lean=3599 (08:56Z)

* Batch 4900..4924: Lean-certified, aggregate ok, M_lean=3599 (08:58Z)

* Batch 4925..4949: Lean-certified, aggregate ok, M_lean=3599 (09:01Z)

* Batch 4950..4974: Lean-certified, aggregate ok, M_lean=3599 (09:04Z)

* Batch 4975..4999: Lean-certified, aggregate ok, M_lean=3599 (09:07Z)

* Batch 5000..5024: Lean-certified, aggregate ok, M_lean=3599 (09:09Z)

* Batch 5025..5049: Lean-certified, aggregate ok, M_lean=3599 (09:12Z)

* Batch 5050..5074: Lean-certified, aggregate ok, M_lean=3599 (09:15Z)

* Batch 5075..5099: Lean-certified, aggregate ok, M_lean=3599 (09:18Z)

* Batch 5100..5124: Lean-certified, aggregate ok, M_lean=3599 (09:20Z)

* Batch 5125..5149: Lean-certified, aggregate ok, M_lean=3599 (09:23Z)

* Batch 5150..5174: Lean-certified, aggregate ok, M_lean=3599 (09:26Z)

* Batch 5175..5199: Lean-certified, aggregate ok, M_lean=3599 (09:29Z)

* Batch 5200..5224: Lean-certified, aggregate ok, M_lean=3599 (09:32Z)

* Batch 5225..5249: Lean-certified, aggregate ok, M_lean=3599 (09:35Z)

* Batch 5250..5274: Lean-certified, aggregate ok, M_lean=3599 (09:38Z)

* Batch 5275..5299: Lean-certified, aggregate ok, M_lean=3599 (09:41Z)

* Batch 5300..5324: Lean-certified, aggregate ok, M_lean=3599 (09:44Z)

* Batch 5325..5349: Lean-certified, aggregate ok, M_lean=3599 (09:47Z)

* Batch 5350..5374: Lean-certified, aggregate ok, M_lean=3599 (09:50Z)

* Batch 5375..5397: Lean-certified, aggregate ok, M_lean=3599 (09:53Z)

* Batch 3596..3620: Lean-certified, aggregate ok, M_lean=5397 (14:06Z)
