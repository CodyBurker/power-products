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

Source size of the emitted module, and kernel cost of `lake env lean Certs/N<nnnnn>.lean`
(`/usr/bin/time -v`; the machine is currently shared, so wall times are not representative;
**user time** is the kernel/elaboration work).

| n | gadgets | runs | repaired | source bytes | bytes/unit n | wall | user |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1000 | 114 | 37 | 49+39 | 2 688 | 2.69 | 2:37 | 0.94 s |
| 1500 | 183 | 57 | 18+18 | 3 389 | 2.26 | pending | pending |
| 3000 | 373 | 102 | 9+7 | 5 889 | 1.96 | pending | pending |
| 6000 | pending | pending | pending | pending | pending | pending | pending |
| 10000 | 1247 | 276 | 13+11 | 18 442 | 1.84 | pending | pending |

At `n = 1000` the old full-list format cost 7.9 KB (7.9 B/unit); the compact format is 2.7 B/unit
(boosted by fixed boilerplate) and 1.84 B/unit at `n = 10000`.

**Projected total for 1001 .. 10000.**  Fitting the measured source bytes of the existing
`N1000, N2000, N3400, N5000, N7500, N10000` compact encodings gives
`bytes ≈ 1.78·n + 330` (the encoding fit without boilerplate was `1.78·n - 330`).  Summing over
`1001..10000` (Σn = 49 495 000) gives **≈ 85–90 MB**, plus ~2–3 MB of decoder/range modules:
safely below the 100 MB gate.  The old format projected to ~350 MB.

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

## 5. Progress log

_Appended as blocks are produced; each entry is committed with the block._

* 2026-12-06: Step 1 gate: decoder, `scripts/cube_pack.py`, separate library,
  `scripts/check_certs.sh`; compact certificates for 1000 (scratch check), 1500, 3000, 10000
  generated and Python-verified.  Highest contiguously certified `M`: 1000 (inherited).
