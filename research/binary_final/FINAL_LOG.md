# FINAL agent log (sprint 2, 2026-12-19)

Owner of: `PowerProductsBinary.lean`, `lakefile.toml` (library `PowerProductsBinary` only),
`scripts/check_binary.sh`, `research/binary_final/LEAN_MAP.md`, this log, later `BinaryDesign/Main.lean`.

## 2026-12-19
- `PowerProductsBinary.lean` written: `PowerProducts.power_products_of_binary (h : BinaryTheorem) :
  PowerProductConjecture`. Certificates for 3 ≤ n ≤ 4095 via `PowerProducts.BinaryCerts.solution_of_le_4099`,
  a verbatim copy of the `Certs/UpTo.lean` chain up to 4099 (imports `Certs.Range*` only up to
  `Range4075_4099`; no certificate for n ≥ 4100). Generated from `Certs/UpTo.lean` by a throwaway
  script (take the `import Certs.Range…` lines with upper end ≤ 4099 and the
  `solution_of_le_K` theorems with K ≤ 4099). NOT YET COMPILED (waiting for the certificate build in
  the main checkout).
- `lakefile.toml`: library `PowerProductsBinary` (roots = ["PowerProductsBinary"]) appended.
- `scripts/check_binary.sh` written and run (not `--full`): (a) spec checksum OK, existing proof
  identical to origin/master 81b5596; (b) tracked BinaryDesign modules build (Compose, Cover,
  Demand, DesignL, Final, Glue, RunCut, Spec); (c) 9 files clean (scanner strips nested block
  comments, docstrings, line comments, strings; tested on a planted file: catches sorry, axiom,
  partial def, @[extern], unsafe); (d) 324 theorems, all within {propext, Classical.choice,
  Quot.sound}; `binary_of_designLOpen` printed; `binaryTheorem` not yet defined (skipped with a
  note; only listed main theorems may be skipped, any other unknown name fails).
- `research/binary_final/LEAN_MAP.md` v1 (top-down map, statuses as of 22:30).
- Partial compile checks of `PowerProductsBinary.lean` (scratch copies, not committed):
  (i) the copied chain with imports up to `Range1794_1818` + a reduction at 1818/1819 compiles
  against the main checkout's certificate oleans, axioms [propext, Classical.choice, Quot.sound];
  (ii) the final `power_products_of_binary` proof compiles against `BinaryDesign.Compose` with a stub
  for `solution_of_le_4099`. Full compile waits for `Certs.Range1819_1843 … Range4075_4099`
  (main checkout build was at N01834 at 22:40, ascending).
- 22:50: Intervals LEAN (7913423, `designL_intervals`). `check_binary.sh` main-theorem list now
  also has `binary_of_specs`, `designL_runCut`, `designL_intervals`, `designL_count` (skipped while
  undefined). Run (not --full): 10 tracked modules build, 11 files clean, 357 theorems audited,
  all within {propext, Classical.choice, Quot.sound}; skipped: designL_count, binaryTheorem.
  Only `BinaryDesign/Count.lean` (CountSpec) is OPEN (uncommitted, early, 85 lines at 22:45).

## Handoff: how to finish (for the main session)

1. When `Count.lean` proves `designL_count (n) (hn : 4096 ≤ n) : CountSpec n` (check the exact
   name/signature; `binary_of_specs` needs `∀ n, 4096 ≤ n → CountSpec n`), create
   `BinaryDesign/Main.lean`:
   ```lean
   import BinaryDesign.Glue
   import BinaryDesign.Count
   import BinaryDesign.Intervals

   /-! # The binary theorem (LEAN): every `n ≥ 4096` has a solution, by Design L. -/

   namespace PowerProducts.DesignL

   open PowerProducts PowerProducts.BinaryObligations

   theorem binaryTheorem : BinaryTheorem := binary_of_specs designL_count designL_intervals

   end PowerProducts.DesignL

   #print axioms PowerProducts.DesignL.binaryTheorem
   ```
   `lake build BinaryDesign.Main`.
2. In `PowerProductsBinary.lean`: add `import BinaryDesign.Main` after `import BinaryDesign.Compose`,
   and before `end PowerProducts`:
   ```lean
   /-- **The Power Products conjecture**, via the binary design. -/
   theorem power_products_binary : PowerProductConjecture :=
     power_products_of_binary DesignL.binaryTheorem
   ```
   plus `#print axioms PowerProducts.power_products_binary` at the end.
3. Once `/home/user/power-products/.lake/build/lib/lean/Certs/Range4075_4099.olean` (and all
   Range files ≤ 4099) exist: in the worktree `cp -rn /home/user/power-products/.lake/build/. .lake/build/`,
   then `lake env lean PowerProductsBinary.lean` and `scripts/check_binary.sh --full`
   (the script already lists `binaryTheorem`, `power_products_of_binary`, `power_products_binary`).

## 2026-12-20 01:05 UTC — final compile and full check (main session)

After the certificate library reached `Certs/Range4075_4099.olean` in the main checkout:
`cp -rn /home/user/power-products/.lake/build/. .lake/build/`, then
`lake env lean PowerProductsBinary.lean` (exit 0;
`'PowerProducts.power_products_binary' depends on axioms: [propext, Classical.choice, Quot.sound]`)
and `scripts/check_binary.sh --full`: (a) `PowerProducts.lean` identical to origin/master, (b) all
13 files build, (c) placeholder scan clean, (d) 375 theorems, axioms within
{propext, Classical.choice, Quot.sound} — **ALL BINARY CHECKS PASSED (--full)**.
So `PowerProducts.power_products_binary : PowerProductConjecture` (Design L for n ≥ 4096 +
certificates for 3 ≤ n ≤ 4099) is LEAN on this branch.

