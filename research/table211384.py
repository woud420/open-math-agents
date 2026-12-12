"""Produce the packed lookup tables and the blocks checked by A211384Certificate."""

from math import isqrt

from certificate211384 import chunks
from sieve211384 import terms


def hints(limit):
    table = [0] * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not table[p]:
            for m in range(p * p, limit + 1, p):
                if not table[m]:
                    table[m] = p
    return table


def packed(name, values, width):
    words = list(chunks(values, width))
    for i in range(0, len(words), 16):
        yield f"private def {name}{i // 16} (i : ℕ) : ℕ :=\n  match i with"
        for j, word in enumerate(words[i:i + 16]):
            yield f"  | {j} => 0x{word:x}"
        yield "  | _ => 0\n"
    yield f"private def {name} (i : ℕ) : ℕ :=\n  match i/16 with"
    for i in range((len(words) + 15) // 16):
        yield f"  | {i} => {name}{i} (i%16)"
    yield "  | _ => 0\n"


def generate():
    limit = 125000
    values, _ = terms(limit)
    width = 8 * ((values[62500].bit_length() + 7) // 8)
    yield from packed("factors", hints(limit), 9)
    yield "def hint (n : ℕ) : ℕ :="
    yield "  (factors (n/256) >>> ((n%256)*9)) % 512\n"
    yield from packed("data", values[50001:62501], width)
    yield "def lookup (n : ℕ) : ℕ :="
    yield "  if n ≤ 50000 then A211384Fifty.lookup n else"
    yield "    let i := n-50001"
    yield f"    (data (i/256) >>> ((i%256)*{width})) % (2^{width})\n"

    yield "def seed (i : ℕ) : ℕ :=\n  match i with"
    for i, value in enumerate(values[62500::500]):
        yield f"  | {i} => 0x{value:x}"
    yield "  | _ => 0\n"


if __name__ == "__main__":
    print("\n".join(generate()))
