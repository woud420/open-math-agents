"""Numerical check of the necessary condition in cube_early_descent.

This only uses terms through the successor of the largest base prime.
It supplies no Lean certificate and makes no assumption on p²+p+1.
"""

import sys

from sieve211384 import terms


def scan(limit):
    a, moduli = terms(limit + 1)
    count = residues = 0
    neighbors = []
    for p in range(7, limit + 1):
        if moduli[p] != 1:
            continue
        count += 1
        x = a[p]
        if x % 16 == 0 and x % 27 == 1:
            residues += 1
        if x * (x - 1) % (2 * a[p + 1]) == 0:
            neighbors.append(p)
    print(f"Base primes from 7 through {limit} = {count}")
    print(f"Both residues = {residues}")
    print("Primes passing the neighbor condition alone", neighbors)
    return count, residues, neighbors


if __name__ == "__main__":
    scan(int(sys.argv[1]) if len(sys.argv) > 1 else 1_200_000)
