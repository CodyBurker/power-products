# TERMINAL — the square for a target n ≡ 1 (mod 4) (Agent D2, round 2, 2026-12-20)

Labels as in RULES.md. Script `terminal.py`, output `terminal_out.txt`.

## 1. What has to be produced

Class n ≡ 1 (N = 2n ≡ 2 mod 8) is one base short (F's T2: the square gadget is the minimal way out).
A genuine solution in the frame: an odd p with p² ∈ E becomes a base; it carries an exponent e
((p²)^e = p^{2e}); a **special piece** P — a few exponents on cells of column p, with signed sum
Σ_P = 2e — replaces the zero-sum condition of column p; one pair 1^z; everything else in zero-sum
tiles of sizes 3, 4, 5. (F's A3/A4: P may have 2–5 cells; P is not zero-sum, so its level in
column p is data and its contribution to the 2-adic sum depends on it.)

The recursion delivers, for n ≡ 1, the pre-gadget object (E minus two free exponents tiled, RULES_T
§4). The terminal lemma converts the *last* step into class 1 into a genuine solution.

## 2. Obstruction recalled (PAPER, D's NEG (a), sharpened)

p² sits at a generic point α_p = p²/N. Every tile is α-balanced, so it meets the elements near α_p in
a set of signed count 0 (even size) — unless the tile also contains elements near another generic
point (2α_p, α_p/2, …). Removing p² alone from a run of quads around α_p is therefore impossible;
the special piece must take an *even* number of elements near α_p together with p², or one element
of the O chain and one of the C chain near α_p must be paired by a tile that carries an
odd-even domino of odd difference elsewhere.

## 3. The square move (TESTED, partial; each found tiling is an identity in (N, p²))

Setting: p² ∈ (N/2, N) lies in an *O-runway* (consecutive odd numbers tiled by run quads) and
p² + 1 (≡ 2 mod 8, an element of C) in a *C-runway* (consecutive elements of C tiled by run quads).
The alignments aO, aC of p², p² + 1 in the quad grids are data (4 × 4 cases). The search tiles: the
end gadget of the last transition (0 → 1 or 2 → 1, end residues as in the recursion), an O-block of
4 or 8 consecutive odd numbers containing p², a C-block of 4 or 8 elements containing p² + 1, with
p² removed, one special piece, one free exponent, the rest in tiles of sizes 3, 4, 5. Each solution
is checked at three non-collinear points (N, p²) ≈ (2^16, 0.6N), (2^18, 0.75N), (2^20, 0.9N); the
element values are affine in (N, p²), so each solution is an identity for all (N, p²) with the
same alignments (PAPER per case).

**First solution (0 → 1, end residues (0, 1, 0, 1), aO = aC = 0):**
- e = p² + 5 (an element of C), special piece **(e − 1) + (e + 1) = 2e**, i.e.
  p^(p²+4) · p^(p²+6) = (p²)^(p²+5): *the square's column is paid by a chord around its own exponent*
  — the same identity as the chord s_{c−i} + s_{c+i} = v_c at the low end (v = 2s), now with the
  doubled element 2e realized by the base p²;
- one domino quad pairing a C-domino near p² with a Clo domino: (N/2+5) + (p²+9) = (N/2+13) + (p²+1);
- one defect five: (N/2+1) + (N/2+9) + (p²+2) = (p²+13) + (N−1) — an odd–even domino at p²
  (difference 11) paid by a Clo pair against Ohi_0;
- free z = N (the pair 1^N). Counts (n3, n4, n5) = (0, 1, 1).
The other alignments use the same three ingredients: e ∈ {p² − 3, p² + 1, p² + 5} and a chord
(e ∓ 1, e ± 1 in O, or e ∓ 4, e ± 4 in C) as special piece (`terminal_out.txt`).

**Coverage: complete.** All 2 × 2 × 16 = 64 cases (last transition 0 → 1 or 2 → 1, both end-residue
rows, all 16 alignments (aO, aC)) have a tiling (`terminal_out.txt`, 0 NONE; the first, slower run
is `terminal_out_run1.txt`). End lengths g = (r_Olo, r_Ohi, r_Clo + 4, r_Chi), blocks of 4 (+4 in
a few O cases) elements. Special piece sizes: 2 cells in 39 cases, 3 in 22, 4 in 3 (the search did
not minimize it). Gadget counts (n3, n5): (0,1) or (0,0) in 59 cases, (1,0) in 3, (0,1) with an
extra quad elsewhere — at most one odd tile beyond the quads in every case. In some cases the
exponent e sits at the low end (e = N/4 + 1, 2e = N/2 + 2 = the value of Clo_0: the "ghost Clo"
— p² carries the exponent whose double is the first element of C) and the special piece is a
C-chord around that value.
Each case is an identity in (N, p²) (three non-collinear test points; all values affine in (N, p²)
within N ≡ 2 mod 8, p² ≡ 1 mod 8): **the terminal lemma is PAPER per case, for every N ≡ 2 (mod 8)
and every odd p with N/2 + O(1) < p² < N − O(1)** (such p exist for N ≥ 64), given the runway
reserves of §4.

## 4. How it fits the recursion (PAPER sketch)

- *Reserve at the square.* The target n is known before the recursion starts, so p is known. Let W
  be the window of the O-block and C-block around p² at the target. Its ancestors (parents of a set
  of consecutive chain elements are consecutive chain elements) form a window W_i of O(1) elements
  in every generation, at the fixed point α_p. Require Q(n_i) to keep W_i inside run-quad reserves,
  exactly like D's eighth sites (they are carried by Φ: Run Lemma; boundary drift ≤ 1 element per
  step, absorbed by keeping 2 spare quads on each side). Only the base must have quads at α_p.
- *The last step* (0 → 1 or 2 → 1) uses the terminal gadget instead of the pre-gadget row: end
  residues as in RULES_T, one free exponent instead of two.
- *Packing* (for B): column p holds the special piece P (2 cells in the solutions found) at a fixed
  level, plus whole tiles in its remaining L_p − |P| cells: L_p − |P| ∈ {0} ∪ [3, ∞), true for
  N ≥ 354 by F's A3 scan with |P| = 3; for |P| = 2 the condition is L_p ∈ {2} ∪ [5, ∞), true as
  soon as 16p ≤ N, i.e. for every admissible p (p ≤ √N) once N ≥ 256. The gadget inventory of the terminal step
  is (n3, n5) of the found row (here (0, 1)).
- *Balance*: P cancels the prime p (Σ_P = 2e), but not the prime 2: its 2-adic contribution is the
  level-weighted signed sum of its cells (and p² has odd part p², level 0). This is one fixed
  item of size ≤ 2·(log₂N)·N that the balance layer absorbs like the loose 1 of class 2; its level is
  data (F's A4).

## 5. Status

Terminal lemma: PAPER (64 explicit cases, each a few linear identities in (N, p²)), conditional on
the runway reserves around p² and p² + 1 (Q(n) item, RULES_T §7). OPEN: a single uniform hand
statement covering the 16 alignments (the pattern "chord around e + one domino quad + one defect
five" is visible in most cases but the search did not enforce it); the base requirement (quads at
α_p in the base tiling); smallest N (the test points are ≥ 2^16).
