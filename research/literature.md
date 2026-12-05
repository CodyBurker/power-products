# Literature check: Friedman "Power Products" (Math Magic, Dec 2000)

**Date:** 2026-12-05
**Scope:** has the general statement (1..2n, n >= 3, always solvable) been proved or disproved; is there an OEIS entry for the solution counts; related known results. About 14 searches and fetches.

## Conclusion

**No published proof, disproof, OEIS entry, or later discussion was found.** The only primary source is still Friedman's page, last updated 2000-12-14.

## Verified facts (pages seen directly)

1. **Hoffman's counts, read from the raw HTML.** `curl https://erich-friedman.github.io/mathmagic/1200.html` gives a table with one cell per value. The digit run "24415442811938173476" splits as:

   | n | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
   |---|---|---|---|---|---|---|---|
   | solutions (Hoffman, Java program) | 2 | 4 | 4 | 154 | 428 | 11938 | 173476 |

   This settles the split; no guessing is needed. Note that the values for n=4 and n=5 are equal (4, 4), so a split that requires strictly increasing values cannot find it. The page does not say what counts as one solution (for example, whether the two sides are ordered, or how pairs with a 1 are treated).
2. **What the page contains.** Solutions for n=3..22, credited to Fondanaiche, Owen, Sundquist and Lapierre. The questions are "Can this always be done with the numbers from 1 to 2n (for n>=3)? How many solutions are there?" There is no proof, conjecture, construction, or claim that the problem is open, and no update since 12/14/00.
3. **OEIS** (JSON search API, `https://oeis.org/search?fmt=json&q=...`). Every query returned no results:
   - `2,4,4,154,428,11938,173476`, plus the subsequences `4,154,428`, `154,428,11938` and `11938,173476`.
   - Halved counts `1,2,2,77,214,5969,86738`, in case side swaps were double-counted.
   - Other increasing splits of the digit run: `2,4,41,544,2811,9381,73476`, `2,4,41,54,428,...`, `2,4,415,442,811,...`, `4,41,54,4281`, and subsequences of these.
   - Text searches for `mathmagic/1200`, `1200.html`, "Friedman power products", "a^b products equal halves" and "pairs a^b equal product 1..2n": nothing relevant. The search `mathmagic` lists Friedman-cited sequences, but none of them is this problem.

   **So the counts are not in OEIS**, which makes them a possible new submission once recounted.
4. **Math Magic index** (https://erich-friedman.github.io/mathmagic/). "Power Products (December 2000) updated 12/14/00". Nearby titles with similar names are unrelated:
   - Power Towers (Oct 2003, https://erich-friedman.github.io/mathmagic/1003.html): digit sums of powers of 2 arranged in columns.
   - Ambiguous Products (Jan 2005, https://erich-friedman.github.io/mathmagic/0105.html): products with the multiplication signs missing.
   - Sum-Product pages (1102.html, 1018.html): titles only, not opened.
5. **Closest related puzzle found:** Open Middle "Exponent Products" by Stephen Cox (https://www.openmiddle.com/exponent-products/). Use digits 1..9 at most once each to make an equation of the form `a^b x c^d = e^f` (the equation is shown only as an image), for example 2^7 x 4^1 = 8^3. A commenter claims 60 solutions (120 with the factors swapped), 48 of them using powers of 1. It is a fixed-size digit puzzle that does not require every number to be used, and it does not cite Friedman.
6. **Checked and not relevant:**
   - IBM Ponder This, Feb 2022 (https://research.ibm.com/blog/ponder-this-february-2022): sums of terms 2^a*3^b.
   - Math Magic Aug 2000 and May 2010 (Friedman numbers, multiplicative partitions).

## Searches with no relevant hits (result lists only)

- `"power products" Friedman "Math Magic" a^b pairs 1 to 2n equal products`: only Friedman-number pages.
- `partition 1..2n into pairs a^b product equal two sides exponents puzzle proof`: related pairing results only:
  - square-sum pairings of 1..2n (College Math. J. 46(4), https://maa.org/sites/default/files/pdf/awards/college.math.j.46.4.264.pdf)
  - prime-sum pairings (https://mathcentral.uregina.ca/mp/previous2007/nov07sol.php)
  - the minimum product difference when 1..2n is split into two halves (OEIS A352813, https://oeis.org/A352813)

  None of these uses exponents.
- Math.SE / MathOverflow search restricted to those sites: no matching thread.
- `"4^3 = 2^6 * 1^5"` and similar strings from the page's example identities: only the Open Middle hit above.
- A French search aimed at diophante.fr (Fondanaiche's site): no matching page.
- Extended search `Erich Friedman "Power Products" December 2000 problem of the month proof all n`: only the Math Magic archive and a general article about the site.

## Guesses and unverified notes

- Methodological analogues (not about exponents): square-sum and prime-sum pairing proofs of 1..2n use block or induction constructions with a Bertrand-type step. A general proof for Power Products may take a similar inductive "extend by a block" form. This is speculation.
- **Scratch brute force (preliminary, not part of the official recount).** Convention used: unordered set of pairs, each pair oriented as base^exp, the two sides unordered, and a 1^b term allowed on either side. Results: n=3: 2, n=4: 4, n=5: 2, n=6: 118. These match Hoffman for n=3 and n=4 but not for n=5 or n=6 (4 and 154). Hoffman's convention therefore probably differs from this one; the recount task needs to work out which convention reproduces his numbers. The script is in the session scratchpad and has not been reviewed.
