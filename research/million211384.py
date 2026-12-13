"""Emit A211384MillionData.lean. Lean checks all hints, terms and seeds."""

from sieve211384 import terms
from table211384 import hints, packed


def generate():
    values, _ = terms(1000000)
    yield "import A211384Million\n"
    yield "/-! Run million211384.py to regenerate. Checked in A211384MillionBatch modules. -/\n"
    yield "namespace A211384Million"
    yield from packed("extra", hints(1000000)[250001:], 10)
    yield "def hint (n : ℕ) : ℕ :="
    yield "  if n ≤ 250000 then A211384Stream.hint n else"
    yield "    let i := n-250001"
    yield "    (extra (i/256) >>> ((i%256)*10)) % 1024\n"

    bounds = [(125000, 250000), (250000, 375000), (375000, 500000)]
    for j, (lo, hi) in enumerate(bounds):
        width = 8 * ((values[hi].bit_length()+7)//8)
        yield from packed(f"data{j}_", values[lo+1:hi+1], width)
        yield f"private def part{j} (i : ℕ) : ℕ :="
        yield f"  (data{j}_ (i/256) >>> ((i%256)*{width})) % (2^{width})\n"
    yield "def lookup (n : ℕ) : ℕ :="
    yield "  if n ≤ 125000 then A211384Stream.lookup n else"
    yield "  if n ≤ 250000 then part0 (n-125001) else"
    yield "  if n ≤ 375000 then part1 (n-250001) else part2 (n-375001)\n"
    yield from packed("checkpoints", values[500000::500], 912)
    yield "def seed (i : ℕ) : ℕ :="
    yield "  (checkpoints (i/256) >>> ((i%256)*912)) % (2^912)\n"
    yield "theorem seed_zero : seed 0 = lookup 500000 := by decide +kernel\n"
    yield "end A211384Million"


if __name__ == "__main__":
    print("\n".join(generate()))
