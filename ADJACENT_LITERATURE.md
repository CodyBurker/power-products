# Adjacent literature — "power products" on 1..2n

**Problem.** For every `n ≥ 3`, split `1..2n` into `n` ordered pairs `(aᵢ,bᵢ)` — each integer used
once, as base *or* exponent — and two sides with `Π aᵢ^{bᵢ} = Π cⱼ^{dⱼ}`.

## Bottom line

No published theorem settles, simplifies, or kills the argument. In prime-exponent coordinates the
condition is a *single* vector equation `Σ σₐ b(a)·v(a) = 0` in `Z^{π(2n)}` whose coefficients are the
exponents themselves; every named family I found (Prouhet–Tarry–Escott, product-multigrades, weighted
zero-sum, absorption) lives in a different lattice or has a different quantifier shape, and the one
family containing a multiplicative member degenerates to unique factorisation exactly at the case we
need. The "large primes" obstruction is not a named theorem — it is a three-line valuation argument
which, sharpened, *forces* structure rather than forbidding it, on a technique that is Sylvester's;
Friedman's December 2000 problem is still listed as open, its counts have no OEIS entry, and I found
no follow-up, counterexample, or generalisation.

---

## Q1. Is this a known identity family?

**PTE.** "For given positive integers m and n with m < n, the Prouhet–Tarry–Escott problem asks if
there exist two disjoint multisets of integers of size n having identical kth moments for 1 ≤ k ≤ m;
in the ideal case one requires m = n−1, which is maximal." — Coppersmith, Mossinghoff, Scheinerman,
VanderKam, [arXiv:2304.11254](https://arxiv.org/abs/2304.11254); framework and generalizations in
Chen Shuwen, [arXiv:2506.11429](https://arxiv.org/abs/2506.11429).

*Satisfied:* `n` terms per side; PTE imposes no distinctness on values.
*Failed:* the equation type. PTE equates power sums `Σ aᵢ^k`, with the **degree** `k` as parameter and
the terms as unknowns; here the exponents are the **coefficients** of fixed vectors `v(aᵢ)`, and the
equation is multiplicative. No PTE theorem mentions a product. Does not resolve an obstacle.

**The multiplicative member: product-multigrades.** `a₁…a_m = b₁…b_m` together with
`Σaᵢ^{k_j} = Σbᵢ^{k_j}`; Guo Xianqiang and Chen Shuwen's observation is that the equal-product equation
is the `k = 0` moment `S₀(A) = S₀(B)` ([eslpower.org/product.htm](https://eslpower.org/product.htm) —
a compendium site, not peer-reviewed). This is the honest "multiplicative multigrade" and the closest
classical object.

*Satisfied:* a genuine product identity across two sides of equal size.
*Failed:* in `S₀` every base occurs **once**. Our `Π a^{b}` is `S₀` of the multiset in which `a` is
repeated `b` times: `Θ(n²)` terms, every value repeated. So the problem is a degree-0 multigrade with
`Θ(n²)` terms — and at degree 0 that is just "two factorisations of one integer into prescribed
parts", i.e. unique factorisation. The moment machinery is *vacuous* at `k = 0`; forcing this problem
into it collapses back to the valuation equation.

*Counting asymmetry (heuristic, not a theorem).* PTE's content is minimal size: degree `m` needs
`n ≥ m+1` terms, the ideal case being extremal. Here `n` terms against `π(2n) ≈ 2n/ln 2n ≪ n`
equations, so the problem looks wildly underdetermined — the right reason to expect existence, but
not a theorem, and the lattice is degenerate (most of `1..2n` share prime support).

---

## Q2. Is the large-prime obstruction a known theorem?

**It is not, and as stated it does not obstruct.** The correct statement (elementary, two lines; no
citation needed):

> Let `b(a)` be the exponent paired with base `a` and `σₐ ∈ {±1}` the side. Balance is equivalent to
> `Σ_{a∈B} σₐ b(a) v_p(a) = 0` for **every** prime `p`. If `3p > 2n` the only multiples of `p` in
> `[1,2n]` are `p` and (when `2p ≤ 2n`) `2p`. Were `p` a base, its `p`-coordinate would be
> `σ_p b(p)` (+ `σ_{2p} b(2p)`), which cannot vanish because the `b`'s are positive and distinct.
> Hence `p` is an exponent; then `2p` as a base is uncancellable, so `2p` is an exponent too.

So every prime `p ∈ (2n/3, 2n]` **and** `2p` for every prime `p ∈ (2n/3, n]` is forced into the
exponent half: 229 of `n = 1000` slots (22.9 %), 14 286 of `n = 10⁵` (14.3 %), 119 293 of `n = 10⁶`
(11.9 %) by sieve count. This *pins down* part of the role assignment and says nothing against
existence. The same equation mod 2 gives a second necessary condition, `Π_{a∈B} a^{b(a)}` a **perfect
square** (checked on n=3, n=4: `2¹²`, `2³⁰`).

**Sylvester's theorem** — the technique behind it. "If n and k are positive integers, with n > k, then
the product of k consecutive integers `Π_{n,k} = n(n+1)···(n+k−1)` is necessarily divisible by a prime
`p > k`." Bauer & Bennett, Math. Comp. 77 (2008),
[pdf](https://www.ams.org/journals/mcom/2008-77-264/S0025-5718-08-02134-0/S0025-5718-08-02134-0.pdf)
/ [doi](https://doi.org/10.1090/S0025-5718-08-02134-0), attributing it to Sylvester.
*Satisfied:* the mechanism — a prime with few multiples in range, hence dividing the product exactly
once. *Failed:* the hypothesis is *consecutive* integers with `n > k`; our product is over a set with
exponents attached. Here the argument is stronger (multiples known exactly) and concludes a role
assignment, not a contradiction. Sylvester-type primes are Erdős–Selfridge's tool against perfect
powers; our target is not one.

**Iterative absorption** (Glock–Kühn–Lo–Osthus): "the trivially necessary divisibility conditions are
sufficient to guarantee a decomposition of any sufficiently large complete r-uniform hypergraph into
edge-disjoint copies of F" ([arXiv:1611.06827](https://arxiv.org/abs/1611.06827)).
*Satisfied:* the meta-principle "a global divisibility condition is the only obstruction" — exactly
the shape of the square condition. *Failed:* no host hypergraph, no density or quasirandomness, and
the condition is one global congruence, not per-vertex degrees. Not applicable.

**Weighted zero-sum.** `D±(G)` is "the smallest ℓ such that each sequence `g₁…g_ℓ` over `G` has a
weighted zero-subsum with weights +1 and −1, i.e. … `Σ_{i∈I} aᵢ gᵢ = 0` for `aᵢ ∈ {+1,−1}`"
(Marchan–Ordaz–Schmid, [arXiv:1308.3316](https://arxiv.org/abs/1308.3316)).
*Satisfied:* the ±1 sign pattern. *Failed:* `G` must be **finite**; ours is the free abelian group
`Z^{π(2n)}`, whose Davenport constant is infinite, and the weights are distinct integers, not a fixed
`A ⊆ Z`.

---

## Q3. Prior work on Friedman's problem

- [mathmagic/1200.html](https://erich-friedman.github.io/mathmagic/1200.html): "Can this always be
  done with the numbers from 1 to 2n (for n≥3)? How many solutions are there?" Solutions for
  `n = 3..22` (Fondanaiche, Owen, Sundquist, Lapierre); John Hoffman's solution counts
  `2, 4, 4, 154, 428, 11938, 173476` for `n = 3..9`. Last updated 12/14/00. No proof, no construction.
- **Still open:** item #5 on [Unsolved Problems](https://erich-friedman.github.io/mathmagic/unsolved.html),
  stated there for `n ≥ 2` (1200.html says `n ≥ 3`; `n = 2` fails — the only coincidence on `1..4`,
  `2⁴ = 4²`, needs a repeated integer).
- **OEIS: nothing.** `2,4,4,154,428,11938,173476`, its 6-term prefix, and `154,428,11938,173476` all
  return "No results" ([search](https://oeis.org/search?q=2%2C4%2C4%2C154%2C428%2C11938%2C173476)).
- **No follow-up, counterexample, or generalisation located** — not found is not evidence of novelty.

---

## Superficial similarities rejected

- **MO 419319 / OEIS A352813** — split `1..2n` into two sets with products as close as possible: same
  pool, no powers, no pairing, and a near-equality objective.
- **Friedman June 2008 #2** ([0608.html](https://erich-friedman.github.io/mathmagic/0608.html)) — how
  close `Σ ± aᵢ^{bᵢ}` can get to 0 on the same pool. Additive, not multiplicative; and for `2n = 6`
  the minimal difference is exactly `1`, from `(1⁵ + 2⁶) − 4³` — the very triple that solves the
  multiplicative version. The two problems separate on the smallest case.
- **Friedman June 2008 #4** — identities preserved by swapping bases and exponents (`2⁴ = 4²`): a
  symmetry condition on a sum, not a balance condition on a product.
- **Choudhry**, Rocky Mountain J. Math. 43 (2013) 763–792,
  [doi:10.1216/rmj-2013-43-3-763](https://doi.org/10.1216/rmj-2013-43-3-763) — the k=0
  product-multigrade again. **UNVERIFIED beyond the title — do not cite for content**; full text not
  obtained this session.
- **Zsigmondy / Catalan–Mihăilescu** — primitive prime divisors of `aⁿ − bⁿ`, consecutive perfect
  powers: no subtraction and no consecutive-power condition here.
- **Erdős–Selfridge** — "the product of consecutive integers is never a power"
  ([doi](https://doi.org/10.1215/ijm/1256050816)): we need *equal* products, not a perfect power, and
  the base set is not consecutive. Overlap is only the Sylvester prime argument.
- **Exact cover / NP-completeness** — a complexity classification, not a barrier to existence for a
  structured family.

## Searched and not found

`multiplicative multigrade`; `equal products of powers` + theorem; `product of powers equal` +
identity; `power products` + Friedman; `"1^5" "2^6" "4^3"`; arXiv full text for papers citing
mathmagic/1200 or restating the problem; OEIS (three count-sequences); a zbMATH/MathSciNet item for
the problem itself; Choudhry full text. Only Friedman's own pages and generic exponent-rules material
surfaced. No scholarly treatment of the existence question located.
