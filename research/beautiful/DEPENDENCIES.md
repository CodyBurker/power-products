# DEPENDENCIES — logical structure of the candidate proofs

## Certified proofs (for comparison)
- W1: certificates (3..5397) + general construction (n ≥ 5398) → `power_products_proven`.
- Design L: binary reduction → absorber → `PartitionOK` interface → Design L fields
  (zero, len, sizesMatch, cover = Count + Intervals + RunCut, bank, chain, maxBound, parity)
  → `binaryTheorem` (n ≥ 4096); + certificates 3..4095 → `power_products_binary`.

## Doubling candidate (target; every arrow is an obligation until marked)
```
binary reduction (LEAN)
  └─ solution(N) ⇐ tiles packed into columns + total 2-adic defect 0
split bijection S1 (LEAN, N ≡ 0 mod 8)        ─┐
group split S2 (LEAN)                          ├─ tile inventory doubles      [agents D, F]
boundary elements for N ≢ 0 mod 8, N → 2N+2    ─┘  (OPEN: residues, n ≡ 1, 2 mod 4 states)
column heights: M(2N) = 2·M(N) + digit corrections (S3, PAPER)                [agents A, B, F]
  └─ packing lemma: inventory + flexible reserve ⇒ packing, preserved by doubling (OPEN)
2-adic balance after split: siblings, δ, column 1 (OPEN)                      [agent C]
closed invariant Q(n) ⇒ Q(2n) ∧ Q(2n+1), base cases (OPEN)                    [agent D]
```
Alternative frameworks (agent E) and the simplified explicit design (agent G) will get their own
graphs here when they exist.
