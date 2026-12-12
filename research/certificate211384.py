"""Generate Lean certificates for the A211384 prefix and its extensions.

Use 20000 for the base table, then 23437 20000 and 50000 23437 for the extensions.
Lean checks every row against the greedy recurrence.
"""

from math import isqrt
from sys import argv

from sieve211384 import terms


def chunks(values, width):
    for offset in range(0, len(values), 256):
        yield sum(v << (width * i) for i, v in enumerate(values[offset:offset + 256]))


def certificate(limit):
    values, _ = terms(limit)
    width = 8 * ((values[-1].bit_length() + 7) // 8)
    k = isqrt(limit)
    yield "private def table (i : ℕ) : ℕ :=\n  match i with"
    for i, word in enumerate(chunks(values, width)):
        yield f"  | {i} => 0x{word:x}"
    yield "  | _ => 0\n"
    yield "def entry (n : ℕ) : ℕ :="
    yield f"  (table (n/256) >>> ((n%256)*{width})) % (2^{width})\n"
    yield "set_option maxRecDepth 20000"
    yield "set_option maxHeartbeats 8000000"
    for i in range(0, limit-2, 512):
        size = min(512, limit-2-i)
        end = i + size
        yield f"\nprivate theorem step{end} : check entry {k} {end} = true := by"
        if i == 0:
            yield "  decide +kernel"
        else:
            yield f"  exact append (len:={size}) step{i} (by decide +kernel)"
    yield f"\ntheorem exclude_prefix {{p : ℕ}} (hp : p ≤ {limit}) (hr : p%12 = 11) (j : ℕ) : a p ≠ 4^j :="
    yield f"  (check_sound step{limit-2} (by decide) p (by omega) hp).2 hr j"


def extension(start, limit):
    """Add an interval after an already verified prefix, in blocks of 512."""
    values, _ = terms(limit)
    width = 8 * ((values[-1].bit_length() + 7) // 8)
    k = isqrt(limit)
    yield "private def extra (i : ℕ) : ℕ :=\n  match i with"
    for i, word in enumerate(chunks(values[start + 1:], width)):
        yield f"  | {i} => 0x{word:x}"
    yield "  | _ => 0\n"
    yield "def lookup (n : ℕ) : ℕ :="
    previous = "A211384Extension.lookup" if start == 23437 else "entry"
    yield f"  if n ≤ {start} then {previous} n else"
    yield f"    let i := n-{start+1}"
    yield f"    (extra (i/256) >>> ((i%256)*{width})) % (2^{width})\n"
    yield "set_option maxRecDepth 20000"
    yield "set_option maxHeartbeats 8000000"
    for i in range(start, limit, 512):
        size = min(512, limit-i)
        end = i + size
        yield f"\nprivate theorem step{end} : block lookup {k} {start-2} {end-start} = true := by"
        if i == start:
            yield "  decide +kernel"
        else:
            yield f"  exact join (len:={size}) step{i} (by decide +kernel)"


if __name__ == "__main__":
    if len(argv) not in (2, 3):
        raise SystemExit("Usage: certificate211384.py LIMIT [PREVIOUS_LIMIT]")
    limit = int(argv[1])
    start = int(argv[2]) if len(argv) == 3 else 2
    if not 2 <= start < limit:
        raise SystemExit("Expected 2 <= previous limit < limit")
    rows = certificate(limit) if len(argv) == 2 else extension(start, limit)
    print("\n".join(rows))
