"""Print the exact Lean cases table consumed by A211384OrderData.

Run next to sieve211384.py with Python 3.10+. Only witness selection uses
a numerical approximation. Each output row is checked by integer arithmetic
here, and the Lean proof verifies the entire scan independently.
"""

from collections import defaultdict
from functools import cache
from math import factorial, gcd, lcm

from sieve211384 import terms


LIMIT = 500000
a, moduli = terms(LIMIT)
primes = [i for i in range(2, LIMIT + 1) if moduli[i] == 1]


def prime_factors(n):
    for q in primes:
        if q * q > n:
            break
        while n % q == 0:
            yield q
            n //= q
    if n > 1:
        yield n


def divisors(n):
    ds = {1}
    for q in prime_factors(n):
        ds |= {q * d for d in ds}
    return ds


@cache
def prime_powers(d):
    n = a[d]
    result = {}
    for q in primes:
        if q * q > n:
            break
        if n % q:
            continue
        b = 1
        while n % q == 0:
            b *= q
            n //= q
        result[q] = b
    if 1 < n <= LIMIT:
        result[n] = n
    return result


def order(x, q, b):
    t = b // q * (q - 1)
    for r in prime_factors(t):
        if pow(x, t // r, b) == 1:
            t //= r
    return t


def witnesses(p):
    # Trial division through 500000 leaves one extra large modulus.
    if p == 219277:
        return [(48728, 55572254773181, [2, 2, 31, 31, 23053, 125423])]
    x = a[p]
    indices = sorted({i * j for i in divisors(p - 1) for j in divisors(p + 1)
                      if i * j <= LIMIT and (p - 1) % (i * j)})
    choices = {}
    for d in indices:
        for q, b in prime_powers(d).items():
            if (x - 1) % b == 0:
                continue
            if q in choices and b <= choices[q][0]:
                continue
            choices[q] = (b, d, order(x, q, b))
    result, t = [], 1
    cutoff = int((p**2.5 + 14000) / 396 / (x.bit_length() - 1) + 1)
    while t <= cutoff:
        q = max(choices, key=lambda r: lcm(t, choices[r][2]))
        b, d, u = choices.pop(q)
        result.append((d, b, list(prime_factors(u))))
        t = lcm(t, u)
    return result


def verify(p, ws):
    from math import prod
    t = 1
    for d, b, factors in ws:
        assert (p*p - 1) % d == 0 and a[d] % b == 0
        k = prod(factors)
        assert pow(a[p], k, b) == 1
        assert all(pow(a[p], k // r, b) != 1 for r in factors)
        t = lcm(t, k)
    assert max(0, 396*t*(a[p].bit_length() - 1) - 14000)**4 > p**10


def main():
    groups = defaultdict(list)
    total = 0
    fac = factorial(1000)
    for p in primes:
        if p <= 125000:
            continue
        x = a[p]
        g = gcd(x, fac)
        if g > 1 and pow(g, 1024, x):
            continue
        h = gcd(x, pow(2, x - 1, x) - 1)
        if h != x and pow(h, 1024, x):
            continue
        total += 1
        ws = witnesses(p)
        verify(p, ws)
        groups[p // 1000].append(str((p, ws)).replace(" ", ""))
    assert total == 480
    print("private def cases (i : ℕ) : List (ℕ × List Witness) :=")
    print("  match i with")
    for i, rows in groups.items():
        print(f"  | {i} => [" + ",\n    ".join(rows) + "]")
    print("  | _ => []")


if __name__ == "__main__":
    main()
