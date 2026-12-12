"""Numerical cross-check for the finite filter in A211384Research.lean."""

import math
import sys


def terms(limit):
    """Return a and the lcm of the terms at proper divisors of each index."""
    values = [0, 1, 3]
    moduli = [1] * (limit + 1)
    for n in range(2, limit + 1):
        if n > 2:
            values.append((values[-1] // moduli[n] + 1) * moduli[n])
        for i in range(2 * n, limit + 1, n):
            moduli[i] = math.lcm(moduli[i], values[n])
    return values, moduli


def scan(limit):
    values, moduli = terms(limit)
    primes = odd_terms = 0
    survivors = []
    window = 0
    for b in range(1, (limit - 1) // 2 + 1):
        # Sum M(b+1) through M(2b), using only sequence terms through b.
        window += moduli[2 * b - 1] + moduli[2 * b] - moduli[b]
        p = 2 * b + 1
        # Every term from index 2 on exceeds 1.
        if p % 12 != 11 or moduli[p] != 1:
            continue
        primes += 1
        a = values[b]
        if a % 2 == 0:
            continue
        odd_terms += 1
        lower = (a.bit_length() + 1) // 2
        upper = ((a + window + 1).bit_length() - 1) // 2
        residue = pow(4, lower, a)
        for j in range(lower, upper + 1):
            if residue == 1:
                survivors.append((p, j, a, a + window + 1, values[p]))
            residue = 4 * residue % a
    print(f"Primes congruent to 11 mod 12 through {limit} = {primes}")
    print(f"Odd halfway terms = {odd_terms}")
    print("Survivors (p, j, a(b), upper bound, a(p))", survivors)
    print("Equalities", [(p, j) for p, j, _, _, actual in survivors if actual == 4**j])


if __name__ == "__main__":
    scan(int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000)
