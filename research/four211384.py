"""Generate a Lean proof of the finite A211384 base case through 4000000."""

from argparse import ArgumentParser
from pathlib import Path

from extend211384 import data, write
from sieve211384 import terms
from table211384 import hints, packed

END = 4_000_000
HALF = END // 2
STEP = 125_000
N = HALF // STEP
BATCH = 25000
ROWS = 500
NS = "A211384GreedyTable"


def header():
    yield f"\nnamespace {NS}"
    yield "open OMA.S_oeis_a211384 A211384Greedy"
    yield "set_option maxHeartbeats 24000000"
    yield "set_option maxRecDepth 48000\n"


def lookup(a):
    for j in range(N):
        yield f"import A211384FourData{j:02}"
    yield from header()
    factors = hints(END)
    for j in range(8):
        lo = j * 500000
        yield from packed(f"factors{j}_", factors[lo + 1:lo + 500001], 11)
    yield "def hint (n : ℕ) : ℕ :="
    for j in range(8):
        lo = j * 500000
        yield f"  if n ≤ {lo + 500000} then"
        yield f"    let i := n-{lo + 1}"
        yield f"    (factors{j}_ (i/256) >>> ((i%256)*11)) % 2048 else"
    yield "  0\n"
    yield "def lookup (n : ℕ) : ℕ :="
    for j in range(N):
        lo = j * STEP
        yield f"  if n ≤ {lo + STEP} then part{j} (n-{lo + 1}) else"
    yield "  0\n"
    bits = a[-1].bit_length()
    yield from packed("seeds", a[HALF::ROWS], bits)
    yield "def seed (i : ℕ) : ℕ :="
    yield f"  (seeds (i/256) >>> ((i%256)*{bits})) % (2^{bits})\n"
    yield "theorem link {s i len : ℕ} (h : sequence hint lookup seed s i = true)"
    yield "    (h' : sequence hint lookup seed (s+i) len = true) :"
    yield "    sequence hint lookup seed s (i+len) = true := by"
    yield "  induction len with"
    yield "  | zero => exact h"
    yield "  | succ j ih =>"
    yield "    rw [sequence,Bool.and_eq_true] at h'"
    yield "    rw [Nat.add_succ,sequence,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl\n"
    yield f"end {NS}"


def batch(i):
    yield "import A211384FourLookup"
    yield from header()
    lo = i * BATCH
    for n in range(lo + ROWS, lo + BATCH + 1, ROWS):
        attr = "private " if n < lo + BATCH else ""
        if lo < HALF:
            statement = f"block hint lookup {max(lo, 25)} {n - max(lo, 25)}"
            extend = f"extend (len:={ROWS})"
        else:
            statement = f"sequence hint lookup seed {(lo - HALF) // ROWS} {(n - lo) // ROWS}"
            extend = "link (len:=1)"
        yield f"{attr}theorem through{n} : {statement} = true := by"
        if n == lo + ROWS:
            yield "  decide +kernel\n"
        else:
            yield f"  exact {extend} through{n - ROWS} (by decide +kernel)\n"
    yield f"end {NS}"


def result():
    for i in range(END // BATCH):
        yield f"import A211384FourBatch{i:03}"
    yield from header()
    for n in range(BATCH, END + 1, BATCH):
        if n <= HALF:
            statement = f"block hint lookup 25 {n - 25}"
            extend = f"extend (len:={BATCH})"
        else:
            statement = f"sequence hint lookup seed 0 {(n - HALF) // ROWS}"
            extend = f"link (len:={BATCH // ROWS})"
        yield f"theorem range{n} : {statement} = true := by"
        if n in (BATCH, HALF + BATCH):
            yield f"  exact through{n}\n"
        else:
            yield f"  exact {extend} range{n - BATCH} through{n}\n"
    yield "theorem initial (n : ℕ) (hn : 0<n) (hu : n≤25) : lookup n=a n := by"
    yield "  have h : ∀ i : Fin 26, 0 < i.val → lookup i.val = a i.val := by decide +kernel"
    yield "  exact h ⟨n,by omega⟩ hn\n"
    yield "theorem checked : ∀ n≤4000000, ¬ Bad n ∧ (169<n → Good n) :="
    yield "  four (seed:=seed) initial range2000000 (by decide +kernel) range4000000\n"
    yield "theorem no_bad (n : ℕ) (h : n≤4000000) : ¬ Bad n := (checked n h).1\n"
    yield "theorem gap {n : ℕ} (hn : 169<n) (hu : n≤4000000) (hc : ¬n.Prime) :"
    yield "    6<a n-a (n-1) := by"
    yield "  have h := mt ((checked n hu).2 hn) hc"
    yield "  rw [floorGap,if_neg (by omega)] at h"
    yield "  omega\n"
    yield "#print axioms no_bad"
    yield "#print axioms gap"
    yield f"end {NS}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    dest = args.out
    dest.mkdir(exist_ok=True, parents=True)
    a, moduli = terms(END)
    del moduli
    for j in range(N):
        lo = j * STEP
        rows = data(j, a[lo + 1:lo + STEP + 1])
        write(dest, f"FourData{j:02}", (s.replace("A211384Extended", NS) for s in rows))
    write(dest, "FourLookup", lookup(a))
    for j in range(END // BATCH):
        write(dest, f"FourBatch{j:03}", batch(j))
    write(dest, "FourComplete", result())


if __name__ == "__main__":
    main()
