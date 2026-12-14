"""Extend the four-million certificate to five million and recover a(47^4)."""

from argparse import ArgumentParser
from pathlib import Path

from extend211384 import data, write
from four211384 import BATCH, END, HALF, N, NS, ROWS, STEP
from sieve211384 import terms
from table211384 import hints, packed

LIMIT = 5_000_000
EXTRA = (LIMIT // 2 - HALF) // BATCH
TARGET = 47**4
START = TARGET // ROWS * ROWS


def header():
    yield f"\nnamespace {NS}.Fifth"
    yield "open OMA.S_oeis_a211384 A211384Greedy"
    yield "set_option maxHeartbeats 32000000"
    yield "set_option maxRecDepth 48000\n"


def lookup(a):
    yield "import A211384FourLookup"
    for j in range(N, LIMIT // 2 // STEP):
        yield f"import A211384FourData{j:02}"
    yield from header()
    factors = hints(LIMIT)
    for j in range(2):
        lo = END + j * 500000
        yield from packed(f"factors{j}_", factors[lo+1:lo+500001], 12)
    yield "def hint5 (n : ℕ) : ℕ :="
    yield f"  if n ≤ {END} then hint n else"
    for j in range(2):
        lo = END + j * 500000
        yield f"  if n ≤ {lo+500000} then"
        yield f"    let i := n-{lo+1}"
        yield f"    (factors{j}_ (i/256) >>> ((i%256)*12)) % 4096 else"
    yield "  0\n"
    yield "def table5 (n : ℕ) : ℕ :="
    yield f"  if n ≤ {HALF} then lookup n else"
    for j in range(N, LIMIT // 2 // STEP):
        lo = j * STEP
        yield f"  if n ≤ {lo+STEP} then part{j} (n-{lo+1}) else"
    yield "  0\n"
    bits = a[-1].bit_length()
    yield from packed("marks", a[END::ROWS], bits)
    yield "def seed5 (i : ℕ) : ℕ :="
    yield f"  (marks (i/256) >>> ((i%256)*{bits})) % (2^{bits})\n"
    yield "theorem join5 {s i len : ℕ} (h : sequenceAt 4000000 hint5 table5 seed5 s i = true)"
    yield "    (h' : sequenceAt 4000000 hint5 table5 seed5 (s+i) len = true) :"
    yield "    sequenceAt 4000000 hint5 table5 seed5 s (i+len) = true := by"
    yield "  induction len with"
    yield "  | zero => exact h"
    yield "  | succ j ih =>"
    yield "    rw [sequenceAt,Bool.and_eq_true] at h'"
    yield "    rw [Nat.add_succ,sequenceAt,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl\n"
    yield f"end {NS}.Fifth"


def statement(prefix, start, end):
    if prefix:
        return f"block hint5 table5 {start} {end-start}"
    return f"sequenceAt {END} hint5 table5 seed5 {(start-END)//ROWS} {(end-start)//ROWS}"


def proof(prefix, n, lo, size):
    if n == lo + size:
        yield "  decide +kernel\n"
    else:
        extend = f"extend (len:={size})" if prefix else f"join5 (len:={size//ROWS})"
        yield f"  exact {extend} through{n-size} (by decide +kernel)\n"


def batch(i):
    yield "import A211384FiveLookup"
    yield from header()
    prefix = i < EXTRA
    lo = HALF+i*BATCH if prefix else END+(i-EXTRA)*BATCH
    for n in range(lo+ROWS, lo+BATCH+1, ROWS):
        attr = "private " if n < lo+BATCH else ""
        yield f"{attr}theorem through{n} : {statement(prefix, lo, n)} = true := by"
        yield from proof(prefix, n, lo, ROWS)
    yield f"end {NS}.Fifth"


def result():
    yield "import A211384FourComplete"
    for i in range(EXTRA+(LIMIT-END)//BATCH):
        yield f"import A211384FiveBatch{i:02}"
    yield from header()
    for prefix, start, end in [(True, HALF, LIMIT//2), (False, END, LIMIT)]:
        for n in range(start+BATCH, end+1, BATCH):
            yield f"theorem range{n} : {statement(prefix, start, n)} = true := by"
            if n == start+BATCH:
                yield f"  exact through{n}\n"
            else:
                extend = f"extend (len:={BATCH})" if prefix else f"join5 (len:={BATCH//ROWS})"
                yield f"  exact {extend} range{n-BATCH} through{n}\n"
    yield "theorem mark : seed5 0 = seed 4000 := by decide +kernel"
    yield f"theorem witness : (advance hint5 table5 {START} (seed5 {(START-END)//ROWS}) {TARGET-START}) ≠ 0 ∧"
    yield f"    6 ∣ advance hint5 table5 {START} (seed5 {(START-END)//ROWS}) {TARGET-START} := by decide +kernel\n"
    yield f"end {NS}.Fifth"


def generate(dest, a):
    for j in range(N, LIMIT // 2 // STEP):
        lo = j * STEP
        rows = data(j, a[lo + 1:lo + STEP + 1])
        write(dest, f"FourData{j:02}", (s.replace("A211384Extended", NS) for s in rows))
    write(dest, "FiveLookup", lookup(a))
    for j in range(EXTRA+(LIMIT-END)//BATCH):
        write(dest, f"FiveBatch{j:02}", batch(j))
    write(dest, "FiveComplete", result())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    generate(args.out, terms(LIMIT)[0])
