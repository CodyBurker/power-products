# Proof draft: the binary design (strongest argument so far)

Status: §1 LEAN, §2–§3 PAPER, §4 is the open step (TESTED only). Notation N = 2n,
odd(x) = x/2^{v₂(x)}, column k = {k·2^i ≤ N}, L(k) = ⌊log₂(N/k)⌋ + 1 its length.

## 1. Reduction (LEAN: `Binary.lean`, `column_design_balanced`)

Assign to every base x a signed exponent f(x). If (Z) Σ_{x ∈ col k} f(x) = 0 for every odd
k ≥ 3 and (D) Σ v₂(x) f(x) = 0, then ∏_{f>0} x^{f} = ∏_{f<0} x^{−f}.

## 2. The bases (PAPER; results R1, R3)

B = {x : odd(x) ≤ N/4}, minus the base 1 if n ≡ 2 (mod 4), plus y = 3j if n ≡ 1 (mod 4)
(j odd, 3 ∤ j, N/12 < j ≤ N/4; (Z) for j and 3 read Σ col + f(y) = 0). |B| = n exactly.
Exponents E = [1, N] \ B: S = odd ∩ (N/4, N/2], O = odd ∩ (N/2, N], V = (2 mod 4) ∩ (N/2, N]
(plus 1 if n ≡ 2; minus y if n ≡ 1).

## 3. Explicit families (PAPER; used in `binary_families.py`)

(a) L = 3 columns (k ∈ (N/8, N/4]): (2k−1) + (2k+3) = 4k+2 (k ≡ 1 mod 4),
    (2k−3) + (2k+1) = 4k−2 (k ≡ 3 mod 4). Uses S and V ∩ {6, 10 mod 16}; 2-defect ±4.
(b) Every column with L ≥ 4: positions split into a residue part of size 0 / 5 / 6 / 7
    (L ≡ 0 / 1 / 2 / 3 with L = 7) or 5 + 6 (L ≡ 3, L ≥ 11), and 4-blocks.
(c) 4-block: two pairs with equal difference {a, c+d | a+d, c}; a 4-term AP in the twisted order
    (t+2d, −(t+3d), −t, t+d) on consecutive positions has 2-defect 0 (GP–AP gadget).
(d) Double 5-gadget (odd x, y, y − x = 8m):
       {y, y+4 | x, x+2, 16m+2},   {y+2, y+6 | x+4, x+6, 16m−2}.
    With x_j = x₀ + 8j, m_j = m₀ − 2j these tile an odd run (x-run), another odd run
    (y_j = x₀ + 8m₀ − 8j) and every other V-pair (16m ± 2); room exists since the odd-length
    columns number ≈ N/48 and m₀ can be taken in (5N/96, 6N/96).
(e) 6-group: {x, x+4, w+4 | x+2, x+6, w} (4 consecutive odds and a pair w, w+4 from V).
(f) The rest of O pairs into dominoes (x, x+2), of V into (16m−2, 16m+2); two dominoes of the
    same difference form a 4-block.
(g) Column 1 is free and absorbs single leftovers; (D) is fixed by reordering inside columns
    (a swap of positions i, j changes the defect by (i − j)(f_j − f_i)) and by signs in column 1.

## 4. Open step (precise obstacle)

Boundary bookkeeping: near N/4, N/2, N and at the ends of the runs of (d), (e), a bounded number
of elements and of residue groups (the 7-groups of the L = 7 columns, ≈ N/256 of them, and an
unpaired 5-group) are not covered by the families. `binary_families.py` solves these with a
small CP-SAT "repair window". To finish a proof one needs
  (i) an explicit (3|4) family for the L = 7 columns that tiles, as (d) does for 5-groups;
  (ii) a fixed finite list of boundary patterns, depending on N modulo a power of 2;
  (iii) a balancing lemma for (D): with ≈ N/16 triples of defect ±4 and free signs in
       column 1, every target of the right parity in the needed range is reachable.
(iii) is easy. (i) and (ii) are the remaining work.

Compared with M3: one prime, no smooth-number tiling, no Φ, no 4-dimensional balance; the whole
construction is defined by divisibility by 2 and sizes. Lean cost: explicit affine families of
pairs, a permutation proof by interval bookkeeping, and `column_design_balanced`.
