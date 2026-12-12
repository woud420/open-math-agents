"""Produce the data and proofs for A211384Prefix.lean, verified with decide +kernel."""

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
    yield "private def entry (n : ℕ) : ℕ :="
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


if __name__ == "__main__":
    print("\n".join(certificate(int(argv[1]))))
