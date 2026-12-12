"""Search the A211384 order obstruction using only terms through (limit-1)//2.

This is a numerical cross-check of A211384Sharp.order_bound. For each prime
p = 11 mod 12, put x = a((p-1)//2). A power of four at p forces x to be odd
and the order of 4 modulo x to be at most floor(cuberoot(p**4/64)).
The search reports all primes passing those two necessary conditions.
"""

from math import isqrt
from sys import argv

from sieve211384 import terms


def cube_root(n):
    lo = 0
    hi = 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def bounded_order(x, cap):
    """Least j in [1, cap] with 4**j = 1 mod x, or None. Requires odd x > 1."""
    if cap < 1 or x.bit_length() > 2 * cap:
        return None
    width = isqrt(cap - 1) + 1
    step = 1
    baby = {}
    for j in range(width):
        baby[step] = j
        step = 4 * step % x
        if step == 1:
            return j + 1
    # No repetition among the baby steps. The first collision gives
    # the first successful exponent in the disjoint intervals of width w.
    current = step
    for i in range(1, width + 1):
        j = baby.get(current)
        if j is not None:
            candidate = i * width - j
            return candidate if candidate <= cap else None
        current = current * step % x
    return None


def scan(limit):
    if limit < 11:
        return 0, 0, []
    a, _ = terms((limit - 1) // 2)
    primes = bytearray([1]) * (limit + 1)
    for n in range(2, isqrt(limit) + 1):
        if primes[n]:
            primes[n*n::n] = bytes((limit - n*n) // n + 1)
    survivors = []
    total = odd = 0
    for p in range(11, limit + 1, 12):
        if not primes[p]:
            continue
        total += 1
        x = a[(p - 1) // 2]
        if x % 2 == 0:
            continue
        odd += 1
        cap = cube_root(p**4 // 64)
        order = bounded_order(x, cap)
        if order is not None:
            survivors.append((p, order))
    return total, odd, survivors


if __name__ == "__main__":
    limit = int(argv[1]) if len(argv) > 1 else 1_000_000
    total, odd, survivors = scan(limit)
    print(f"Primes congruent to 11 mod 12 through {limit} = {total}")
    print(f"Odd halfway terms = {odd}")
    print("Survivors (prime, order)", survivors)
    if survivors:
        values, _ = terms(max(p for p, _ in survivors))
        print("Powers of four", [p for p, _ in survivors
                                 if 4**((values[p].bit_length() - 1) // 2) == values[p]])
