"""Generate kernel certificates excluding exact squares by four prime crossings."""

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path

from extend211384 import write
from table211384 import packed

START = 2_250_000
STEP = 50_000
ROWS = 1000
WIDTH = 25
LIMIT = 25_000_000


def sieve(n):
    table = bytearray(b"\1") * (n + 1)
    table[0:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if table[p]:
            table[p * p::p] = bytes((n - p * p) // p + 1)
    return table


def four(p, table):
    # Choose one interval and cover it with three smaller ones.
    x = p * p
    t = table.find(b"\1", 7 * p // 5)
    while True:
        d, r = divmod(x, t)
        if p // 8 <= r <= p // 5 and r + d <= 93 * p // 100:
            break
        t = table.find(b"\1", t + 1)
        if not p < t <= 3 * p // 2:
            raise ValueError(("first", p))
    intervals = []
    u = table.find(b"\1", 2 * t)
    while 0 < u <= min(LIMIT, 33 * p // 10):
        length, offset = divmod(x, u)
        if offset + length <= p:
            intervals.append((offset, offset + length, u))
            if len(intervals) % 12 == 0:
                edge = r + d
                hits = []
                for j in range(3):
                    step = min((i for i in intervals if i[1] >= edge + (j == 1)), default=None)
                    if step is None:
                        break
                    edge = step[0]
                    hits.append(step[2])
                if len(hits) == 3 and edge <= r:
                    return sum(a << (WIDTH * i) for i, a in enumerate([t, *hits]))
        u = table.find(b"\1", u + 1)
    raise ValueError(("cover", p))

def batch(table, lo, hi):
    codes = [0]
    indices = []
    for p in range(lo + 1, hi + 1):
        if table[p]:
            codes.append(four(p, table))
            indices.append(len(codes) - 1)
        else:
            indices.append(0)
    yield "import A211384FourCheck\n"
    yield "namespace A211384FourCheck\n"
    yield "set_option maxHeartbeats 20000000"
    yield "set_option maxRecDepth 40000\n"
    bits = len(codes).bit_length()
    yield from packed("offset", indices, bits)
    yield from packed("crossing", codes, WIDTH * 4)
    yield "private def code (p : ℕ) : ℕ :="
    yield f"  let i := p - {lo+1}"
    yield f"  let j := (offset (i/256) >>> ((i%256)*{bits})) % {1<<bits}"
    yield "  (crossing (j/256) >>> ((j%256)*100)) % (2^100)\n"
    for i in range(lo, hi, ROWS):
        end = min(i + ROWS, hi)
        yield f"private theorem b{end} : Covered {i} {end} :="
        yield f"  covered (code:=code) (s:={i}) (i:={end-i}) (by decide +kernel) (by decide)\n"
        prev = "b" if i == lo + ROWS else "c"
        if i > lo:
            yield f"theorem c{end} : Covered {lo} {end} := join {prev}{i} b{end}\n"
    yield "end A211384FourCheck"

def checked(n):
    yield "import A211384ResChecked"
    for i in range((n - START) // STEP):
        yield f"import A211384FourBatch{i:03}"
    yield "\nnamespace A211384FourCheck\nopen OMA.S_oeis_a211384\n"
    for hi in range(START + 2 * STEP, n + 1, STEP):
        prev = "c" if hi == START + 2 * STEP else "all"
        yield f"theorem all{hi} : Covered {START} {hi} := join {prev}{hi - STEP} c{hi}"
    last = "c" if n == START + STEP else "all"
    yield f"\ntheorem strict {{p : ℕ}} (hp : p.Prime) (hl : 3≤p) (hu : p≤{n}) :"
    yield "    (a p)^2 < a (p^2) := by"
    yield f"  rcases le_or_gt p {START} with h|h"
    yield "  · exact A211384ResidueBound.strict hp hl h"
    yield f"  exact {last}{n} p h hu hp\n"
    yield "#print axioms strict\nend A211384FourCheck"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("limit", type=int)
    args = parser.parse_args()
    if not START < args.limit <= 7_500_000 or args.limit % STEP:
        parser.error("Use a multiple of 50000 above 2250000 through 7500000")
    args.out.mkdir(exist_ok=True, parents=True)
    table = sieve(LIMIT)
    for i, lo in enumerate(range(START, args.limit, STEP)):
        write(args.out, f"FourBatch{i:03}", batch(table, lo, lo + STEP))
        print("Generated through", lo + STEP, flush=True)
    write(args.out, "FourChecked", checked(args.limit))


if __name__ == "__main__":
    main()
