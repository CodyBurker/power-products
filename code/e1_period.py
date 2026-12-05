"""Task 1: per-period count of o with o, o+D both coprime to 210.

Claim (brief): #{r mod 210 : gcd(r,210)=gcd(r+D,210)=1}
              = prod_{p in {3,5,7}} (p - 1 - [p does not divide D]) >= 15.
"""
from math import gcd

P = (3, 5, 7)

def formula(D):
    prod = 1
    for p in P:
        prod *= (p - 2) if (D % p) else (p - 1)
    return prod

def brute(D):
    return sum(1 for r in range(210) if gcd(r, 210) == 1 and gcd(r + D, 210) == 1)

def main():
    rows = []
    for D in range(1, 210):
        b, f = brute(D), formula(D)
        rows.append((D, b, f, b == f))
    bad = [r for r in rows if not r[3]]
    print("D in 1..209, formula mismatches:", len(bad))
    for D, b, f, ok in bad:
        print(f"  D={D:3d} brute={b:3d} formula={f:3d}")
    # split by parity of D
    even = [r for r in rows if r[0] % 2 == 0]
    odd = [r for r in rows if r[0] % 2 == 1]
    print("even D: min brute =", min(r[1] for r in even),
          "at D =", [r[0] for r in even if r[1] == min(x[1] for x in even)])
    print("odd  D: max brute =", max(r[1] for r in odd),
          "; all odd brute counts:", sorted(set(r[1] for r in odd)))
    print("all D: min brute =", min(r[1] for r in rows),
          "at D =", [r[0] for r in rows if r[1] == min(x[1] for x in rows)])
    # which even D attain 15
    d15 = [r[0] for r in even if r[1] == 15]
    print("count of even D with brute==15:", len(d15))
    print("  they are exactly even D coprime to 3,5,7?",
          all(gcd(D, 105) == 1 for D in d15) and
          all(brute(D) == 15 for D in range(2, 210, 2) if gcd(D, 105) == 1))
    print("  smallest:", d15[:8])
    # table for D divisible by 3/5/7 and products (even values)
    print("\nD even divisible by selected primes:")
    for d in (2, 4, 6, 10, 14, 18, 30, 42, 70, 210):
        if d < 210:
            print(f"  D={d:3d} factors 3:{d%3==0} 5:{d%5==0} 7:{d%7==0}  brute={brute(d):3d} formula={formula(d):3d}")
    # Verify the 'any block of 210 consecutive ints contains exactly c(D)' claim
    print("\nblock-invariance check for D=2 and D=6 over offsets 0..209:")
    for D in (2, 6):
        counts = {sum(1 for o in range(s, s + 210)
                      if gcd(o, 210) == 1 and gcd(o + D, 210) == 1)
                  for s in range(0, 210)}
        print(f"  D={D}: distinct 210-block counts = {sorted(counts)}")

if __name__ == "__main__":
    main()
