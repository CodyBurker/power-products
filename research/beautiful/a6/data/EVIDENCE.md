# A6 evidence records (Agent A, adjustment 6)

All runs: Python 3.13 (`/home/user/power-products/.venv/bin/python`), one core, `nice`.
"Exact" = `build_n.verify` (Agent N's verifier, copied unchanged from `exp/beauty-n`): the 2n
(base, exponent) pairs use every number 1..2n exactly once and the two products agree prime by
prime. No run uses search, randomness, retries or a fallback: the builder applies fixed rules
and raises `Fail` at the first violated obligation; a `Fail` is counted as a failure.
TESTED is not PROVED: a sweep says nothing beyond its range.

## E1. ANTIPODE builder, full sweep (run 2 = final code)

* implementation: `scripts/antipode.py` at commit `7c1ce30` (unchanged since; diagonal count by
  the parity law)
* command: `antipode.py 3 20000`; output `data/sweep_3_20000_run2.txt`
* range: every n with 3 ≤ n ≤ 20000
* verification: exact, every n
* result: 19811 ok, 187 failures, last failure n = 621. **Every n with 622 ≤ n ≤ 20000 passes.**
* failures by cause: no room for the loaded pairs and minimal triples (R1; last n = 190), the
  square outside the loaded zone (R4; n ≡ 1 mod 4; last n = 621), usable height < 3 and
  degenerate small cases (n ≤ 30).
* completion line: `range 3..20000: 19811 ok, 187 failures; last failure 621`

## E2. ANTIPODE builder, run 1 (code before the parity-law rewrite)

* implementation: `scripts/antipode.py` as of commit `1ba26b1` (release rule
  a₁ = min(a, need) minus parity); started 05:14 UTC from the working tree, which matched that
  commit as far as the history shows
* command, range, verification: as E1; output `data/sweep_3_20000_run1.txt`
* result: identical to E1 line by line (`diff` of the failure lines is empty)
* completion line: `range 3..20000: 19811 ok, 187 failures; last failure 621`

## E3. ANTIPODE builder, sparse large n

* implementation: `scripts/sample_large.py` (argument `antipode`), builder at `7c1ce30`
* n: 100000..100015, 1000000..1000007, and 304 values from a fixed linear congruential
  sequence in (20000, 400000); 328 values, max 1000007
* verification: exact, every n
* result: 328 ok, 0 failures; output `data/sample_large.txt`
* completion line: `sample_large: 328 values of n (max 1000007), 328 ok, 0 failures`

## E4. Big-integer checks

`antipode.py n` (single n) compares the two products as Python integers in addition to the
prime-by-prime check: n = 128, 191, 200 (main builder), n = 128, 200, 700..707 (`antipode7.py`):
all OK.

## E5. Counts by n mod 8 (PROOF_SKETCH §2)

* implementation: `scripts/counts_check.py` (definitions by interval counts against closed forms)
* command: `counts_check.py 16 2000000`; output `data/counts_check_16_2000000.txt`
* result: `counts_check 16..2000000: 1999985 ok, 0 failures; first failures []`
* cross-check builder against closed forms (a, W, c3, released, number of minimal triples),
  n in 128..1199 and 5000..5016: 1027 built, 0 mismatches (one-off script, see LOG 05:27–05:36)

## E6. Room inequalities R1, R4 (PROOF_SKETCH §5) as arithmetic statements

* implementation: `scripts/room_check.py` (column counts by interval counts)
* command: `room_check.py 64 2000000`; output `data/room_check_64_2000000.txt`
* result: R1 false for 88 values, last n = 190; R4 false for 52 values, last n = 621; smallest
  margins by dyadic range in the output file
* agreement with the builder (E2 output): R1 false ⟺ failure "not enough small elements" for all n in
  166..20000 that do not fail earlier for another reason (3 mismatches below, at 157, 161, 165);
  R4 false ⟹ builder failure for all n ≥ 354
  (the builder passes by luck at n = 205, 209, 285, 353)

## E7. Variant ANTIPODE-7 (sevens as single tiles)

* implementation: `scripts/antipode7.py` at commit `84bd4f4` (unchanged since)
* command: `antipode7.py 3 4000`; output `data/sweep7_3_4000.txt`; exact, every n
* completion line: `range 3..4000: 3821 ok, 177 failures; last failure 621`
* full sweep to 20000 and large sample: E8, E9

## E8. Variant ANTIPODE-7, full sweep

* implementation: `scripts/antipode7.py` at commit `84bd4f4` (unchanged since)
* command: `antipode7.py 3 20000`; output `data/sweep7_3_20000.txt`
* range: every n with 3 ≤ n ≤ 20000; verification: exact, every n
* result: 19821 ok, 177 failures, last failure n = 621. **Every n with 622 ≤ n ≤ 20000 passes.**
* completion line: `range 3..20000: 19821 ok, 177 failures; last failure 621`

## E9. Variant ANTIPODE-7, sparse large n

* implementation: `scripts/sample_large.py antipode7` (same 328 values of n as E3; the script
  was given its module argument after the E3 run, the list of n is unchanged)
* verification: exact, every n; output `data/sample_large7.txt`
* completion line: `sample_large [antipode7]: 328 values of n (max 1000007), 328 ok, 0 failures`

## E10. Negative result: block-order torques against the greedy

Scratch variant (not in the repository) with every tile written as "piece block above piece
block" (torques constant by tile type): the baseline greedy hypothesis fails for 808 of the n
in 622..1499 (e.g. n = 700: 1748 > 380 + 1020). One-off, recorded in LOG 05:20–05:27.
