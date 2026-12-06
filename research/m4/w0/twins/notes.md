# H1 (w0/twins): exponent partition with twins by construction — notes

_Branch `w0/twins` (from `m4/structure`). Labels: PAPER, CHECKED (script named), PROVEN, CONJ.
Python is untrusted. Started 2026-12-06._

## Scope (after coordinator updates)
Target n ≤ 2000 together with zero-sum quads (levers agent, `m4/research`). Deliver interface I1
of `research/m4/structure/w0_proof.md`: squares with p ≤ 20 (≤ 1 with p > 10), explicit T_W(A),
block count, gap-1 pair density; report the resulting W1 threshold.

## Facts found so far (CHECKED, `explore.py`, `gaps.py`)
* Composition of E (n = 2000, A = 3882, |E| = 1996): (A/6, A/2]: 425 elements (rough 296,
  class 2: 73, class 4: 23, class 7: 15, ~17 singletons); (A/2, A]: 1453 elements in 106
  classes (rough 443, 2: 223, 3: 148, 4: 110, 5: 89, 7: 62, 9: 49, ...); (A, hi]: 118.
  E is dense (about 0.75) in (A/2, A], sparse (about 0.33) below A/2.
* Classes with run >= 96 indices (one M1 chunk of 2 periods): n = 1000: only s = 1, 2;
  n = 2000: s = 1, 2, 3, 4; n = 6000: s <= 7, 9. At A <= 4000 most of E lies in classes whose
  run is shorter than two periods (period of class s is 210 s in value).
* Removing the rough numbers of (A/2, A] from E leaves max gap 10 (n = 2000); removing the rough
  numbers of (A/3, A] or of (A/6, A] creates gaps 15-101 (violates I1(a)).

## W0 (T) with quads, provable form (CHECKED, scratch copy of levers `tlevers.py`)
supply - 3 - (max(sum K_g - 4H, sum min(K_g, Sid_g)) + 10): -183 at A = 1000, -189 at 2000,
-161 at 3000, -124 at 4000, -62 at 5000, -4 at 6000, >= 0 from about 6100. Below A = 6000 the
binding term is the quad *capacity* (sum K_g - 4H, H = sum_types floor(NP_type/2) small at low A).
