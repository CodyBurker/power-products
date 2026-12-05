"""
Formalization & Automated Certifier for Erich Friedman's Power Products Conjecture
(Math Magic, December 2000: https://erich-friedman.github.io/mathmagic/1200.html)

Usage:
    python3 certify_power_products.py
"""

from collections import Counter
from typing import List, Tuple, Optional
from sympy import factorint


Pair = Tuple[int, int]


def prime_exponents(pairs: List[Pair]) -> Counter:
    """Compute the prime factorization exponent vector of prod_{(a,b) in pairs} a^b."""
    exps: Counter = Counter()
    for a, b in pairs:
        for p, e in factorint(a).items():
            exps[p] += b * e
    return exps


def verify_solution(n: int, lhs: List[Pair], rhs: List[Pair]) -> Tuple[bool, str]:
    """Verify that (lhs, rhs) is a valid solution for n >= 3."""
    if n < 3:
        return False, f"n={n} < 3"
    nums = [x for pair in (lhs + rhs) for x in pair]
    if len(nums) != 2 * n:
        return False, f"Expected {2 * n} numbers, got {len(nums)}"
    if sorted(nums) != list(range(1, 2 * n + 1)):
        return False, f"Numbers are not a permutation of 1..{2 * n}"
    cl = prime_exponents(lhs)
    cr = prime_exponents(rhs)
    if cl != cr:
        return False, f"Prime exponent mismatch: {dict(cl)} != {dict(cr)}"
    return True, "OK"


def find_solution_backtrack(n: int) -> Optional[Tuple[List[Pair], List[Pair]]]:
    """
    Simple automated solver for small n using prime-exponent balancing.
    Uses 1 as a free exponent sink when needed.
    """
    primes = [p for p in range(2, 2 * n + 1) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]
    # Precompute factorizations
    facts = {x: factorint(x) for x in range(1, 2 * n + 1)}

    # Check if any prime p > n exists; it MUST appear as an exponent (or with base 1)
    used = [False] * (2 * n + 1)
    lhs: List[Pair] = []
    rhs: List[Pair] = []
    diff: Counter = Counter()  # lhs_exps - rhs_exps

    # Order numbers largest-first to prune early
    def dfs(remaining_pairs: int) -> bool:
        if remaining_pairs == 0:
            return all(v == 0 for v in diff.values())

        # Pick the largest unused number as a base or exponent
        # Actually, pick the largest unused number x and decide its role
        x = max(i for i in range(1, 2 * n + 1) if not used[i])
        used[x] = True

        # If x is a prime > n, x cannot be a base unless 2x <= 2n (impossible since x > n),
        # so x MUST be an exponent!
        must_be_exp = (len(facts[x]) == 1 and x in facts[x] and x > n)

        candidates = [y for y in range(1, 2 * n + 1) if not used[y]]
        # Try x as exponent (y^x)
        for y in candidates:
            used[y] = True
            fy = facts[y]
            # Try putting (y, x) on LHS
            for p, e in fy.items():
                diff[p] += x * e
            lhs.append((y, x))
            if dfs(remaining_pairs - 1):
                return True
            lhs.pop()
            for p, e in fy.items():
                diff[p] -= x * e

            # Try putting (y, x) on RHS
            for p, e in fy.items():
                diff[p] -= x * e
            rhs.append((y, x))
            if dfs(remaining_pairs - 1):
                return True
            rhs.pop()
            for p, e in fy.items():
                diff[p] += x * e

            used[y] = False

        if not must_be_exp:
            # Try x as base (x^y)
            fx = facts[x]
            for y in candidates:
                used[y] = True
                for p, e in fx.items():
                    diff[p] += y * e
                lhs.append((x, y))
                if dfs(remaining_pairs - 1):
                    return True
                lhs.pop()
                for p, e in fx.items():
                    diff[p] -= y * e

                for p, e in fx.items():
                    diff[p] -= y * e
                rhs.append((x, y))
                if dfs(remaining_pairs - 1):
                    return True
                rhs.pop()
                for p, e in fx.items():
                    diff[p] += y * e

                used[y] = False

        used[x] = False
        return False

    if dfs(n):
        return lhs, rhs
    return None


def emit_lean_theorem(n: int, lhs: List[Pair], rhs: List[Pair]) -> str:
    """Emit a Lean 4 theorem certifying Solution n."""
    lhs_str = ", ".join(f"({a}, {b})" for a, b in lhs)
    rhs_str = ", ".join(f"({a}, {b})" for a, b in rhs)
    return (
        f"theorem certified_n_{n} : Nonempty (Solution {n}) :=\n"
        f"  ⟨{{ lhs := [{lhs_str}],\n"
        f"     rhs := [{rhs_str}],\n"
        f"     valid := by decide,\n"
        f"     eqProd := by decide }}⟩\n"
    )


if __name__ == "__main__":
    print("Searching & certifying solutions for n = 3..6:")
    for n in range(3, 7):
        sol = find_solution_backtrack(n)
        assert sol is not None, f"No solution found for n={n}"
        lhs, rhs = sol
        ok, msg = verify_solution(n, lhs, rhs)
        print(f"n={n}: {msg} | LHS={lhs} | RHS={rhs}")
        if n <= 5:
            print(emit_lean_theorem(n, lhs, rhs))