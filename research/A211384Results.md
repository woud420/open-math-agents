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
| [MillionChecked](A211384MillionChecked.lean), `A211384Million.bounded`, `square` | The conjecture holds through 750000. Among primes p ≤ 866, p² gives a unit step exactly when p = 5. |
| [MillionPrime](A211384MillionPrime.lean), `prime_lower`, `floor`, `even_lower` | For primes p ≡ 11 mod 12 with a(p)=4ʲ, p ≥ 1000151 and j ≥ 451. A composite unit step at n ≥ 26 with a(n) an even prime power requires n ≥ 3000906068403. |
| [SquareBound](A211384SquareBound.lean), `no_square_factor`, `squarefree` | For any n, if a(n) is a prime power and p² divides n with p prime then p > 500000. Hence all indices of prime-power terms through 250000000000 are squarefree. |
| [SquareBound](A211384SquareBound.lean), `strict`, `exponent` | For odd primes p ≤ 500000, a(p)² < a(p²). At a unit step with 1000 < p ≤ 500000, the equality a(p²)=a(p)ᵐ forces m > 256. |
| [SquareCubic](A211384SquareCubic.lean), `A211384SquareBound.cubic` | For every prime 500 < p ≤ 144900, a(p)³ < a(p²−1). |

The half-index test in MillionPrime needs terms only through 500000.
The exponent floor uses the lcm of the terms at six divisors of 990990.
“Million” refers to the size of the input to the certificate generator.
The range of the original conjecture is the one proved by `bounded`.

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

## A square without a unit step

Write X = a(p), Y = X−1 and g = a(p²)−a(p²−1), with p an odd prime.
[SquareGap](A211384SquareGap.lean) proves that a prime-power term at
p² forces g to divide X and a(p²) = g Xᵐ with m positive. Indeed,
g ≤ X by the recurrence. If X = rᵗ and a(p²) = rˢ, reduction modulo
Y forces g = r^(s mod t) or g = X. Cancelling g then gives the exact
power. This argument does not require a unit step.

For d dividing p²−1 and b dividing a(d) with gcd(b,X)=1, the order
of X modulo b divides m. The growth estimate gives
(396 m ⌊log₂ X⌋ − 14000)⁴ ≤ p¹⁰ with truncated subtraction.
[GapOrder](A211384GapOrder.lean) and [OrderGap](A211384OrderGap.lean)
use checked order certificates to exceed that bound. The Fermat tests
are only necessary conditions. Lean proves coverage and verifies the
orders independently of the Python witness search.

For an arbitrary unit step at p², [SquareInterval](A211384SquareInterval.lean)
shows a(p²)−a(p(p−1)) is X or at least X².
[GapDescent](A211384GapDescent.lean) gives an analogous alternative
for k dividing n and k−1 dividing n−1. Equality a(p²)=X² itself forces
a unit step. For p ≥ 5, [SquareResidue](A211384SquareResidue.lean)
then gives X ≡ 1 mod 54. More generally 27 divides mY for any unit
step at p² with a(p²)=Xᵐ. For p ≥ 7, [PlusOne](A211384PlusOne.lean)
also rules out X+1 twice a prime in the equality case.

[Joint](A211384Joint.lean), [CrossingBoth](A211384CrossingBoth.lean)
and [LargeMirror](A211384LargeMirror.lean) constrain values on either
side of p using p²−s²=(p−s)(p+s).
For s ≥ 2 with s² < p, put U=a(p−s), E=X−U and F=a(p+s)−X.
Under square equality, if a(p²−s²)=U a(p+s), then E < F and
U(F−E) < E² by [Convex](A211384Convex.lean). Its `root` theorem
gives U a(d) < E² for d dividing both p−1 and s when p±s and U
are prime and a(p+s) < 2U.

## Effective abc

The [OpenAI effective abc proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean)
provides `log_radical_bound`. The following results use its explicit
height threshold on log a(n), which can be extremely large. The
finite computations do not cover the interval up to that threshold.

- [ABCRadical](A211384ABCRadical.lean) bounds log(x/rad x) for every
  divisor x of a(n−1) at a unit step.
- [ABCSquare](A211384ABCSquare.lean) shows that if a(n)=rᵗ for
  r prime and x² divides a(n−1) with log x ≥ δ log a(n), then δt < 2
  above the threshold at δ/2, for 0 < δ < 1.
- [ABCPredecessor](A211384ABCPredecessor.lean) proves that at any
  sufficiently large composite unit step with prime-power term, the
  preceding term cannot be a perfect power. Under the weaker condition
  rad(a(n−1))² ≤ a(n−1), n must be p² for a prime p, with X prime
  and a(n)=X². [ABCCross](A211384ABCCross.lean) bounds the sum of
  a(p+s)−X+1 for 2 ≤ s, s² ≤ p, p+s prime by a strict upper bound X.

## Counting results

[Single](A211384Single.lean) bounds the number of powers of each fixed prime
through N by O(N/log N), uniformly in the prime. [AllPowers](A211384AllPowers.lean)
bounds their union by O(N log log N / log N).
[Many](A211384Many.lean) proves that for every 0 < c < 1, the proportion of
indices through N with at most c log log N / log log log N distinct prime
divisors of a(n) tends to zero. [Before](A211384Before.lean) proves the analogous result for a(q²−1)
relative to primes q ≤ N. [Collisions](A211384Collisions.lean)
bounds the number of unit steps with either adjacent term having
at most c log log N distinct prime factors by o(N), for c < 1.
This uses all indices as the denominator. These bounds allow isolated
exceptions.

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

Continue in the same 4.33.1 project. The generated input is about 54 MB
and is kept out of Git. Use a writable copy of the research directory.
Run the batches in order to limit peak memory. The ranges below use
zsh or Bash brace expansion.

```sh
python3 "$src/million211384.py" > "$src/A211384MillionData.lean"
build_a211384 OrderSquare SquareInterval SquareRatios Crossing GapDescent \
  TwoCrossings SquareLift OrderPair CrossingSum HalfMultiplier Joint \
  IntervalCosts CrossingLeft CrossingBoth SquareTwin PlusOne QuotientDrop \
  LongSquares SquareGap GapOrder Progression ExponentDigits ShiftedCrossing \
  Mirror Largest LargeMirror PrimeMirror Convex HalfGap SquareApprox
build_a211384 Million MillionBound MillionData MillionLinks MillionBatch{01..15} \
  MillionPrefix MillionPrime OrderData OrderGap SmallExponent ExponentTest \
  LongData LongUpper SquareBound SquareResidue Cubic CubicData SquareCubic \
  MillionBatch16 MillionBatch17 MillionChecked
printf '%s\n' 'import A211384SquareBound' 'import A211384MillionChecked' \
  '#print axioms A211384SquareBound.squarefree' \
  '#print axioms A211384Million.bounded' | lake env lean --stdin
```

For the standalone abc development, use the `lean` project in
[openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
with Lean 4.34.1 and its pinned Mathlib. Use a fresh shell and repeat
the path and function setup above. Build the proof module before its
applications. The sequence here is a standalone copy of the recurrence.

```sh
lake build OAI.NumberTheory.ABC.Effective.Main
build_a211384 ABCSequence ABCRadical ABCSquare ABCPredecessor ABCCross
printf '%s\n' 'import A211384ABCCross' \
  '#print axioms A211384ABC.eventually_not_power' | lake env lean --stdin
```

For counting, use a separate Mathlib 4.36.0 Lake environment, a fresh shell
and the same function and path setup. Build the two standalone developments
separately, as each root defines its own copy of the sequence.

```sh
build_a211384 Sieve LogCount Strong Single Uniform AllPowers Many \
  SquareSieve Before Collisions Conflict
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
