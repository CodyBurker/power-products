# L2 scorecard: residue classes (updated 2026-12-06 21:10 UTC)

## Best candidate argument

The four classes differ by one parameter each:

| n mod 4 | bases | exponents | change of the layout |
|---|---|---|---|
| 0, 3 | B₀ | E₀ | none |
| 2 | B₀ \ {1} | E₀ ∪ {1} | column 1 starts at position 1 (`start1`) |
| 1 | B₀ ∪ {j²}, j = 3b | E₀ \ {j²} | pair (j², e) \| (j, 2e), e = 3b²; column j starts at position 1 |

For n ≡ 1 the pair is the exact identity (j²)^e = j^(2e) (defect 0, never flipped), and
{j² | e, 2e} = {9b² | 3b², 6b²} is the T1 triple at a' = 3b²: the class-1 design is the pure
design with one T1 triple handed to the gadget and column 3b one cell shorter.

| item | value |
|---|---|
| essential ideas | 1 (trivial identity (a²)^e = a^(2e) supplies the missing base) |
| exceptional cases | 0 beyond the class split |
| constants | 9 (a = 3b), existence of b for N ≥ 2003 (proved for n ≥ 4096) |
| pages | ¼ (replaces E1's 3j ghost: two ghost columns, 7 special exponents) |

## Status

* LEAN (`Residues.lean`): gadget identity and item (`sq_gadget`, `sqItem_valid`, `sqItem_size`),
  choice function `bOf`/`jOf`/`eOf` with `bOf_spec`, `gadget_spec`, `ghost_field`, `gadget_exps`,
  `colLen_jOf`; `mul_pow_le_iff`; `base_iff_not_isExp`; `oddPart` lemmas.
* PAPER (`LOG.md`): what is forced; no uniform base set; minimality of the pair gadget.
* Owned elsewhere: base count (P), O1_baseEnum and length_expList (X), Composition (A).

## Dead ends

* Pairing two short columns, {k, 2k, 3k}, 3^m: see LOG.
* A base set uniform over the four classes: impossible inside the scheme (LOG).
