"""Produce witnesses for the upper interval of A211384Prefix.lean."""

from math import isqrt
from sieve211384 import terms


def witness(p, a):
    """Encode a proper divisor of p, a prime half-index, or a term index."""
    for d in range(2, isqrt(p) + 1):
        if p % d == 0:
            return 10000 + d
    b = p // 2
    if all(b % d for d in range(2, isqrt(b) + 1)):
        return 0
    ds = [d for d in range(2, 10001) if (p - 1) % d == 0]
    for d in ds:
        if a[d] % 2 == 0:
            return d
    for d in reversed(ds):
        residue = 1
        for _ in range(3000):
            residue = 4 * residue % a[d]
            if residue == 1:
                break
        else:
            return d
    raise ValueError(f"no witness at {p}")


def witnesses():
    a, _ = terms(10000)
    data = [witness(p, a) for p in range(20051, 40002, 12)]
    print("private def witness (i : ℕ) : ℕ :=")
    print("  let row := match i / 256 with")
    for i in range(0, len(data), 256):
        word = sum(d << (16 * j) for j, d in enumerate(data[i:i+256]))
        print(f"    | {i//256} => 0x{word:x}")
    print("    | _ => 0")
    print("  (row >>> ((i%256)*16)) % 65536")


if __name__ == "__main__":
    witnesses()
