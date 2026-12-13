"""Generate A211384 prefix certificates. All numerical data are checked by Lean."""

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path

from sieve211384 import terms
from table211384 import hints, packed

BASE = 500_000
STEP = 125_000
ROWS = 500
BATCH = 25_000


def write(dest, name, lines):
    (dest / f"A211384{name}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")


def data(j, values):
    width = 8 * ((values[-1].bit_length() + 7) // 8)
    yield "import A211384Extended\n"
    yield "namespace A211384Extended"
    yield from packed(f"words{j}_", values, width)
    yield f"def part{j} (i : ℕ) : ℕ :="
    yield f"  (words{j}_ (i/256) >>> ((i%256)*{width})) % (2^{width})\n"
    yield "end A211384Extended"


def lookup(limit, count):
    for j in range(count):
        yield f"import A211384ExtData{j:02}"
    yield "\nnamespace A211384Extended"
    yield "open OMA.S_oeis_a211384\n"
    bits = isqrt(limit).bit_length()
    factors = hints(limit)
    for j in range(0, count, 4):
        lo = BASE + j * STEP
        yield from packed(f"hint{j}_", factors[lo + 1:lo + 4 * STEP + 1], bits)
    yield "def hint (n : ℕ) : ℕ :="
    yield "  if n ≤ 500000 then A211384Million.hint n else"
    for j in range(0, count, 4):
        lo = BASE + j * STEP
        yield f"  if n ≤ {lo + 4 * STEP} then"
        yield f"    let i := n-{lo + 1}"
        yield f"    (hint{j}_ (i/256) >>> ((i%256)*{bits})) % {1 << bits} else"
    yield "  0\n"
    yield "def lookup (n : ℕ) : ℕ :="
    yield "  if n ≤ 500000 then A211384Million.lookup n else"
    for j in range(count):
        lo = BASE + j * STEP
        yield f"  if n ≤ {lo + STEP} then part{j} (n-{lo + 1}) else"
    yield "  0\n"
    yield "theorem initial (n : ℕ) (hn : 0 < n) (hu : n ≤ 500000) : lookup n = a n := by"
    yield "  rw [lookup,if_pos hu]"
    yield "  exact A211384Million.lookup_exact n hn hu\n"
    yield "end A211384Extended"


def batch(i):
    lo = BASE + i * BATCH
    yield "import A211384ExtLookup\n"
    yield "namespace A211384Extended"
    yield "set_option maxRecDepth 48000"
    yield "set_option maxHeartbeats 24000000\n"
    for j in range(ROWS, BATCH + 1, ROWS):
        scope = "private " if j < BATCH else ""
        yield f"{scope}theorem through{lo+j} : block hint lookup {lo} {j} = true := by"
        if j == ROWS:
            yield "  decide +kernel\n"
        else:
            yield f"  exact extend (len:={ROWS}) through{lo+j-ROWS} (by decide +kernel)\n"
    yield "end A211384Extended"


def result(end):
    for j in range((end - BASE) // BATCH):
        yield f"import A211384ExtBatch{j:03}"
    yield "\nnamespace A211384Extended"
    yield "open OMA.S_oeis_a211384\n"
    yield "set_option maxRecDepth 48000"
    yield "set_option maxHeartbeats 12000000\n"
    for n in range(BASE + BATCH, end + 1, BATCH):
        yield f"theorem range{n} : block hint lookup {BASE} {n-BASE} = true := by"
        if n == BASE + BATCH:
            yield f"  exact through{n}\n"
        else:
            yield f"  exact extend (len:={BATCH}) range{n-BATCH} through{n}\n"
    yield f"theorem exact_table (n : ℕ) (hn : 0 < n) (hu : n ≤ {end}) : lookup n = a n :="
    yield f"  (prefix_sound initial (by decide) range{end} n hn hu).1\n"
    yield f"theorem checked {{n : ℕ}} (hn : 1 < n) (hc : ¬ n.Prime) (hl : n ≤ {end}) :"
    yield "    a n = a (n-1)+1 ↔ n = 10 ∨ n = 25 :="
    yield f"  bounded initial (by decide) range{end} hn hc hl\n"
    yield f"theorem square {{p : ℕ}} (hp : p.Prime) (hl : p ≤ {isqrt(end)}) :"
    yield "    a (p^2) = a (p^2-1)+1 ↔ p = 5 := by"
    yield "  have hn : ¬ (p^2).Prime := Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)"
    yield "  have := hp.two_le"
    yield "  rw [checked (by nlinarith : 1 < p^2) hn"
    yield f"    ((Nat.pow_le_pow_left hl 2).trans (by decide : ({isqrt(end)}:ℕ)^2 ≤ {end}))]"
    yield "  constructor"
    yield "  · rintro (h|h)"
    yield "    · by_cases hh : p ≤ 3 <;> nlinarith"
    yield "    · nlinarith"
    yield "  · rintro rfl; decide\n"
    yield "end A211384Extended"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("limit", type=int)
    parser.add_argument("--through", type=int)
    args = parser.parse_args()
    end = args.through or args.limit
    if not BASE < end <= args.limit <= 4_000_000 or args.limit % STEP or end % BATCH:
        parser.error("Require multiples of 125000 for limit and 25000 for through, above 500000.")
    args.out.mkdir(exist_ok=True, parents=True)
    if args.through is None:
        values, moduli = terms(args.limit)
        del moduli
        count = (args.limit - BASE) // STEP
        for j in range(count):
            lo = BASE + j * STEP
            write(args.out, f"ExtData{j:02}", data(j, values[lo + 1:lo + STEP + 1]))
        del values
        write(args.out, "ExtLookup", lookup(args.limit, count))
        for j in range((args.limit - BASE) // BATCH):
            write(args.out, f"ExtBatch{j:03}", batch(j))
    write(args.out, "ExtChecked", result(end))


if __name__ == "__main__":
    main()
