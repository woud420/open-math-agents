"""Generate kernel-checked lower bounds for unit steps at prime squares."""

from argparse import ArgumentParser
from math import gcd, isqrt
from pathlib import Path

from extend211384 import write
from sieve211384 import terms
from table211384 import packed

START = 1000
STEP = 50000
ROWS = 2000
RADIX = 1 << 22


def divisors(n):
    result = [1]
    for p in range(2, isqrt(n) + 1):
        if n % p:
            continue
        layer = result[:]
        while n % p == 0:
            n //= p
            layer = [d * p for d in layer]
            result.extend(layer)
        if n == 1:
            break
    if n > 1:
        result += [d * n for d in result]
    return result


def witness(a, p, n):
    x = a[p]

    def candidates():
        yield p + 1
        yield 2 * (p + 1)
        yield from sorted({i * j for i in divisors(p - 1) for j in divisors(p + 1)
                           if p < i * j <= n}, reverse=True)

    for d in candidates():
        if d > n or (p * p - 1) % d:
            continue
        m = a[d] // gcd(a[d], x - 1)
        r = x + 2 if gcd(x, m) > 1 else m - pow(x, -1, m)
        if 2 * p <= n and r <= x + 1:
            continue
        if x**5 < (x * ((x - 1) * r + 1))**2:
            return d + RADIX * r
    raise ValueError(f"no witness at {p}")


def header():
    yield "\nnamespace A211384ResidueBound"
    yield "open A211384Extended OMA.S_oeis_a211384\n"
    yield "set_option maxRecDepth 48000"
    yield "set_option maxHeartbeats 24000000\n"


def batch(a, moduli, n, lo, hi):
    values = []
    offsets = []
    for p in range(lo + 1, hi + 1):
        if moduli[p] == 1:
            values.append(witness(a, p, n))
        offsets.append(len(values))
    bits = len(values).bit_length()
    width = max(values).bit_length()
    yield "import A211384ResidueBound"
    yield "import A211384ExtLookup"
    yield from header()
    yield from packed("offset", offsets, bits)
    yield from packed("residue", values, width)
    yield "private def code (p : ℕ) : ℕ :="
    yield f"  let i := p - {lo + 1}"
    yield f"  let j := ((offset (i/256) >>> ((i%256)*{bits})) % {1 << bits}) - 1"
    yield f"  (residue (j/256) >>> ((j%256)*{width})) % (2^{width})\n"
    for i in range(lo, hi, ROWS):
        end = min(i + ROWS, hi)
        yield f"private theorem r{end} : scan lookup code {n} {lo} {end-lo} = true := by"
        if i == lo:
            yield "  decide +kernel\n"
        else:
            yield f"  exact extend (k:={end-i}) r{i} (by decide +kernel)\n"
    yield f"theorem c{hi} : Covered lookup {n} {lo} {hi} :="
    yield f"  covered r{hi} (by decide)\n"
    yield "end A211384ResidueBound"


def theorem(n):
    yield "import A211384ExtChecked"
    yield "import A211384MillionChecked"
    for i in range(n // STEP):
        yield f"import A211384ResBatch{i:03}"
    yield from header()
    for hi in range(2 * STEP, n + 1, STEP):
        prev = "c" if hi == 2 * STEP else "cover"
        yield f"theorem cover{hi} : Covered lookup {n} {START} {hi} :="
        yield f"  join {prev}{hi - STEP} c{hi}\n"
    yield f"theorem checked {{p : ℕ}} (hp : p.Prime) (hl : {START} < p) (hu : p ≤ {n})"
    yield "    (hs : a (p^2) = a (p^2-1)+1) :"
    yield f"    (a p)^5 < (a (p^2))^2 ∧ (p ≤ {n//2} → (a p)^3 < a (p^2)) := by"
    yield f"  have h := result exact_table cover{n} hp hl hu hs"
    yield "  exact ⟨h.1,fun h' => h.2 (by omega)⟩\n"
    yield f"""theorem strict {{p : ℕ}} (hp : p.Prime) (hl : 3 ≤ p) (hu : p ≤ {n}) :
    (a p)^2 < a (p^2) := by
  have h := (A211384Strict.product hp.one_lt hp hl (dvd_refl _)).1
  rw [← sq,← sq] at h
  refine lt_of_le_of_ne h ?_
  intro he
  have hs := A211384GapDescent.equality hp hl he.symm
  by_cases hi : p ≤ 1000
  · have h5 := (A211384Million.square hp hi).mp hs
    subst p
    rw [← exact_table 5 (by decide) (by decide),
      ← exact_table (5^2) (by decide) (by decide)] at he
    exact (by decide +kernel : ¬ (lookup 5)^2 = lookup (5^2)) he
  have hh := (checked hp (by omega) hu hs).1
  rw [← he, ← pow_mul] at hh
  exact (Nat.pow_le_pow_right (A211384Research.positive _ hp.pos)
    (by decide : 2*2 ≤ 5)).not_gt hh
"""
    yield "end A211384ResidueBound"
    yield "\n#print axioms A211384ResidueBound.checked"
    yield "#print axioms A211384ResidueBound.strict"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("limit", type=int)
    args = parser.parse_args()
    n = args.limit
    if not 500000 < n <= 4000000 or n % 250000:
        parser.error("Use an extended table with limit divisible by 250000")
    args.out.mkdir(exist_ok=True, parents=True)
    a, moduli = terms(n)
    for i in range(n // STEP):
        lo, hi = max(i * STEP, START), (i + 1) * STEP
        write(args.out, f"ResBatch{i:03}", batch(a, moduli, n, lo, hi))
        print("Generated through", hi, flush=True)
    write(args.out, "ResChecked", theorem(n))


if __name__ == "__main__":
    main()
