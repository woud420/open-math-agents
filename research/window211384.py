"""Numerical checks of window_strict and double_deleted for A211384.

Use the independent divisor sieve. No terms past p+1 enter either test.
This experiment does not provide a Lean certificate.
"""

from math import gcd, lcm
import sys

from sieve211384 import terms


def window(a, moduli, p):
    x = a[p]
    for t in range(p - 2, max(25, (p + 1) // 2, p - 200), -1):
        u, v = a[t - 1], a[t]
        if 2 * u < x:
            break
        if moduli[t] == 1 or gcd(u, x) != 1 or (x - v) * gcd(v, x) > v:
            continue
        low = lcm(v, a[p - 1])
        high = lcm(u, a[p + 1])
        start = (u * x // low + 1) * low
        end = ((v * x - 1) // high) * high
        if end <= start:
            return t
    return None


def deletion(a, p):
    y = a[p - 1]
    for v in range(3, p, 2):
        if (p - 1) % v:
            continue
        d = (p - 1) // v
        extra = a[2 * d] // gcd(a[2 * d], y)
        if (y + 2) % extra:
            return v
    return None


def scan(limit):
    a, moduli = terms(limit + 1)
    count = crossed = residue = doubled = 0
    remaining = []
    for p in range(101, limit + 1):
        if moduli[p] != 1:
            continue
        count += 1
        if window(a, moduli, p):
            crossed += 1
        elif a[p] % 54 != 1:
            residue += 1
        elif deletion(a, p):
            doubled += 1
        else:
            remaining.append(p)
    print("Primes", count)
    print("Window exclusions", crossed)
    print("Additional mod 54 exclusions", residue)
    print("Additional deletion exclusions", doubled)
    print("Remaining", remaining)
    return count, crossed, residue, doubled, remaining


if __name__ == "__main__":
    scan(int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000)
