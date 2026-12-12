# A211384 research results

The [conjecture](../statements/oeis-a211384.lean) remains open. A unit step means
`a n = a (n-1) + 1`. The distinction between a prime-power **index** and a
prime-power **term** matters throughout.

## Finite results

| File and theorem | Conclusion |
| --- | --- |
| [Count](A211384Count.lean) and [Pairs](A211384Pairs.lean), `A211384Pairs.count`, `mem_iff`, `eliminate` | The 741 pairs with both p and (p−1)/2 prime, p ≡ 11 mod 12 and 100043 ≤ p ≤ 250000 all fail the power-of-four test. |
| [HalfMillion](A211384HalfMillion.lean), `A211384Stream.bounded` | For every composite n through 250000 a unit step occurs exactly at 10 and 25. |
| [HalfMillion](A211384HalfMillion.lean), `no_prime`, `prime_lower`, `floor` | If p is prime, p ≡ 11 mod 12 and a(p) = 4ʲ, then p ≥ 500111 and j ≥ 323. The larger range only requires terms through the half-index. |
| [Layers](A211384Layers.lean), `candidate` | Under these prime hypotheses (731j)⁴ ≤ p⁵, with additional congruences for every prime power dividing j. |
| [Powers](A211384Powers.lean), `no_power` | For prime q with 97 < q ≤ 125000, a(q) is never a perfect power with base and exponent greater than one. |
| [Even](A211384Even.lean), `lower` | If n ≥ 26 is composite, a(n) is an even prime power and n gives a unit step, then n ≥ 750333036963. |

## Descent and products

Suppose n gives a unit step. For an odd prime p with p² dividing n and
p²−1 dividing n−1, [Descent](A211384Descent.lean) proves the square itself
gives a unit step whenever a(p²) is a prime power. If a(n) is a prime power,
this local hypothesis is automatic and the proof also gives p > 500. The rounding gap
at p² is at most a(p). Its residue modulo a(p)−1 is a power of the base.
The base cannot divide the gap because the predecessor term at p² divides
the one at n. This leaves exactly 1.

- [OddSquare](A211384OddSquare.lean) proves a(p²) = a(p)ᵐ for some m ≥ 2.
  For D = a(p+1) − a(p), one has Dᵐ > a(p), and a(p+1) divides Dᵐ−1
  for even m or Dᵐ+1 for odd m.
- [Nested](A211384Nested.lean) proves the exponent relative to a(p) factors
  through a(p²) when p² < n and a(n) is a prime power. In particular it is composite at p^(2k) for k > 1.
- [Amplification](A211384Amplification.lean) proves that at every odd n > 1
  with a prime-power term, the product of the terms at its prime factors
  divides a(n), with multiplicities included. At a unit step with prime
  factors 5 ≤ p < q and p ≤ 2435, multiply this lower bound by a(d)+1
  whenever d divides every prime factor minus one.
- [SquareGrowth](A211384SquareGrowth.lean) and [SquareOrder](A211384SquareOrder.lean)
  assume p ≥ 5 prime, a(p) = 4ʲ and a(3p²) a prime power. They give
  a(3p²) ≥ 16 a(p)⁹ when 3 does not divide j, and ≥ 16 a(p)⁶³ if
  120 divides p²−1 and gcd(21,j) = 1.
- [Eleventh](A211384Eleventh.lean) proves a(p)⁵ < 16 D¹¹ in the branch
  a(3p²) ≤ 8 a(p)³ with the same prime and prime-power hypotheses.

The descent leaves prime squares and indices without the paired divisor
conditions. A unit step alone also does not imply that a(n) is a prime power.

## Counting results

[Single](A211384Single.lean) bounds the number of powers of each fixed prime
through N by O(N/log N), uniformly in the prime. [AllPowers](A211384AllPowers.lean)
bounds their union by O(N log log N / log N).
[Many](A211384Many.lean) proves that for every 0 < c < 1, the proportion of
indices through N with at most c log log N / log log log N distinct prime
divisors of a(n) tends to zero. These bounds allow isolated exceptions.

## Checking the files

For the finite and algebraic proofs, use a Lean 4.33.1 Lake environment
with Mathlib and the compiled OMA statement and reductions through
`OMAReductions.R_oeis_a211384_R1_H1_R1`. Set `src` to the absolute path
of this research directory. Run the following from the Lake project.
Use a fresh output directory per toolchain.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
build_a211384() {
  for suffix in "$@"
  do
    name="A211384$suffix"
    lake env lean --root="$src" -o "$out/$name.olean" "$src/$name.lean" || return 1
  done
}
build_a211384 Prefix Research Strict Extension Fifty Hundred Stride Range \
  Certificate Table Blocks Sound Count Pairs Stream StreamSound StreamData \
  StreamBlocks Propagation Powers Amplify FirstRatio Gain Amplification \
  OddSquare StreamBound Floor HalfMillion Descent Nested Even PrimeExponent \
  Mixed Quarter Layers Sharp Orders Jump Signs SignedFactors Multiples \
  Rigidity SquarePeriod Successor Seventh Eleventh SquareGrowth SquareOrder \
  SquarePlateau PlateauResidues PlateauExponent PlateauFive Primitive Twin \
  Shared Products MixedModulus Multiplier Offsets Sparse Semigroup
```

For counting, use a separate Mathlib 4.36.0 Lake environment, a fresh shell
and the same function and path setup. Build the two standalone developments
separately, as each root defines its own copy of the sequence.

```sh
build_a211384 Sieve LogCount Strong Single Uniform AllPowers Many
build_a211384 Super Windows
```

To reproduce the extended table from this directory, run
`python3 stream211384.py | cmp - A211384StreamData.lean`.
The Lean kernel checks the supplied data against the recurrence.
For example, in the 4.33.1 environment the following reads back key results.

```sh
printf '%s\n' 'import A211384Nested' '#print axioms A211384Stream.bounded' \
  '#print axioms A211384Stream.no_prime' '#print axioms A211384Descent.square' \
  '#print axioms A211384Nested.not_prime' | lake env lean --stdin
```
