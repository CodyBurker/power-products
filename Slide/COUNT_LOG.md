# Slide/Count.lean — Lemma C3 (class counts of column heights), agent LC

Status: **LEAN, complete** (`lake build Slide.Count`; no sorry/admit/native_decide/axiom;
`#print axioms` of every main theorem: `[propext, Classical.choice, Quot.sound]`).
Namespace `PowerProducts.Slide`; imports `LN.Counting` only. `L := Nat.log 2 N`,
`cnt r := classCount (height N) (oddCols N) r` (LN's definitions, `LN.Inventory` / `LN.Columns`).

## Main statements (all `N : ℕ`, no hypotheses)

| theorem        | upper                                   | lower                                          |
|----------------|-----------------------------------------|------------------------------------------------|
| `count_class1` | `60·cnt 1 ≤ N + 60·(L/4)`               | `N ≤ 60·cnt 1 + 60·(L/4) + 63`                 |
| `count_class2` | `120·cnt 2 ≤ N + 120·((L+5-6)/4)`       | `N ≤ 120·cnt 2 + 120·((L+5-6)/4) + 127`        |
| `count_class3` | `15·cnt 3 ≤ N + 15·((L+2)/4)`           | `N ≤ 15·cnt 3 + 15·((L+2)/4) + 15`             |
| `count_class0` | `30·cnt 0 ≤ N + 30·((L+1)/4)`           | `N ≤ 30·cnt 0 + 30·((L+1)/4) + 31`             |
| `count_odd`    | `12·(cnt 1 + cnt 3) ≤ N + 12·(L/4 + (L+2)/4)` | `N ≤ 12·(cnt 1 + cnt 3) + 12·(L/4 + (L+2)/4) + 24` |

`(L+5-s)/4` is exactly the number of heights `s, s+4, …` (least height `s` of the class, ≥ 3)
that are `≤ L+1`. Checked numerically for all N < 20000 before formalizing (all tight-ish).

`count_coarse`: the requested shape `m·cnt ≤ N + m·(L + c)`, `N ≤ m·cnt + m·(L + c)`:
class 1: c = 0 / 2; class 2: c = 0 / 2; class 3: c = 1 / 1; odd (m = 12): c = 1 / 2.

## Adjusted heights (`use`)

* `classCount_diff use use' ks r j (hj : ks.countP (fun k => use k ≠ use' k) ≤ j) :
   classCount use ks r ≤ classCount use' ks r + j ∧ classCount use' ks r ≤ classCount use ks r + j`
* `count_adjusted N j use (hj : (oddCols N).countP (fun k => use k ≠ height N k) ≤ j)`:
  the four class bounds above for `classCount use (oddCols N) r`, each error term increased by
  `m·j` (m = 60, 120, 15, 30). For the odd count combine `classCount_diff` for r = 1, 3 with
  `count_odd` (error 2j) by `omega`.

## Log versus N

* `log_mul_le N (hN : 8192 ≤ N) : 630 * Nat.log 2 N ≤ N` (630·13 = 8190 ≤ 8192: best constant at
  the threshold for this linear form). Helper `mul_le_two_pow_of_ge13 : 13 ≤ L → 630·L ≤ 2^L`.
  E.g. at N ≥ 8192: `60·(L/4) ≤ 15L ≤ N/42`, `120·((L-1)/4) ≤ 30L ≤ N/21`.
  NB the constant terms (63, 127, …) do not shrink: at N = 8192 the class-2 lower error
  `120·3 + 127 = 487` exceeds N/40 = 204.8 — downstream margins must be checked with the exact forms.

## Helper lemmas (also usable downstream)

`colsOfHeight N h` (= LN's filter length), `height_ge_three`, `height_le_log` (any k),
`colsOfHeight_eq_zero` (h < 3 or h ≥ L+2), `colsOfHeight_bounds` (3 ≤ h:
`N/2^(h+1) ≤ c_h ≤ N/2^(h+1)+1`), `sum_mod4` (reindex a residue-class sum), `sum_trunc`,
`geom16` (`15·Σ_{j<K}⌊M/16^j⌋ ≤ 16M ≤ 15·Σ + 15K + 16⌊M/16^K⌋`), `classSum_bounds`,
`classCount_eq_classSum`, `class_core`, `countP_le_add`.

## Remaining

Nothing for C3 as briefed. Possible: sharper odd-adjusted form (a changed column moves the odd
count by ≤ 1, not 2) if a downstream margin needs it.
