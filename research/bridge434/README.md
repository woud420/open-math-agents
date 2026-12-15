# A211384 on Lean 4.34.1

The bridge uses one definition of the sequence for the analytic growth
and effective abc proofs. At any sufficiently large prime p with a unit
step at p², set A = a(p²), B = A−1, X = a(p), and Y = a(p−1).

* [ScaleCount](../A211384ScaleCount.lean) bounds the number of prime factors
  of a sufficiently large tight index by 278(⌊log₂⌊log₂ n⌋⌋+1).
  [ScaleOpposite](../A211384ScaleOpposite.lean) gives k^401 < p^400
  when n=kp, n−1=(k−1)q have consecutive term quotients at primes p,q,
  for sufficiently large p and k≥2. The preparation script extracts
  the needed greedy lemmas into A211384ScaleMinimal.
* [ScaleOrigin](../A211384ScaleOrigin.lean) proves that sufficiently
  late intervals of doubling quotient two begin at indices with at
  least three prime factors counting multiplicity. The bridge reuses
  the 4.33.1 proofs in ProngClimb, ProngEntry and ProngFall.
* [ScalePacking](../A211384ScalePacking.lean) bounds the number of drops
  to two. [ScaleProngGrowth](../A211384ScaleProngGrowth.lean) bounds the
  lcm required of the earlier quotients for every prime divisor of a drop.
* [ScaleWeighted](../A211384ScaleWeighted.lean) proves constancy of the
  quotients under a single weighted bound at sufficiently large prime
  squares. The result is uniform in q,R when (2qR)^1601≤p.
* [ScaleQuantified](../A211384ScaleQuantified.lean) gives a uniform
  superpolynomial lower bound for quotient differences in either
  orientation. [ScaleTwin](../A211384ScaleTwin.lean) finds a smaller
  bad index given two primes between two occurrences of quotient two
  and a composite predecessor of the doubled second prime.
* [ScaleDescent](../A211384ScaleDescent.lean) uses individual jump bounds in a general interval to force a smaller composite unit step at an interior multiple of a prime.
* [A211384Bridge](A211384Bridge.lean) proves X² < A and A < M¹⁰⁰, where
  M is the product of distinct primes outside XY of multiplicity 1 to 6
  in AB. It locates a large such prime in a rounding multiplier.
* [A211384BridgePrune](A211384BridgePrune.lean) retains a product greater
  than A^(1/200) after removing primes at most (log₄ A)/400 and prime
  divisors of any positive Z with Z⁴⁰⁰ ≤ A. This also holds with
  multiplicity 1 or 2 outside X.
* [A211384BridgeShort](A211384BridgeShort.lean) combines the growth
  bound at the short endpoint with the same pruning estimate outside
  a(p(p−1)) when A − a(p(p−1)) < X².
* [A211384BridgeDiscrepancy](A211384BridgeDiscrepancy.lean) bounds
  the contribution of primes first accounted for at M = a((p²−1)/q),
  q prime, by comparing M with a(cp), where c equals (p−1)/q or
  (p+1)/q. With H = (A−X)/(XY) the contribution times a(c) divides
  both M and |HM − (XH+1) a(cp)/X|.
* [A211384BridgeZero](A211384BridgeZero.lean) shows that a vanishing
  discrepancy forces every prime of B outside Y to divide M. If
  A − a(p(p−1)) ≥ X² then q is an odd divisor of p−1 and H shares
  a nontrivial factor with B/M.

* [A211384BridgeShift](A211384BridgeShift.lean) rules out zero
  discrepancy at every q with q^1601 ≤ p if H ≤ p^(2D), for each
  fixed D and sufficiently large p.
* [A211384BridgeLast](A211384BridgeLast.lean) proves that at most
  one contributing prime q can have zero discrepancy, for every H.
  It must be the largest contributing q and no new factor can be
  assigned to the final rounding step.
  [A211384BridgeExceptions](A211384BridgeExceptions.lean) shows that
  for H ≤ p^(2D) and sufficiently large p, at most 400 prime divisors
  can give zero discrepancy, including those that contribute nothing.
  Every such q divides p−1 and satisfies q^401 > p.
* [A211384BridgeWindow](A211384BridgeWindow.lean) strengthens the
  estimate to A < M⁴⁵ and studies the same product M₅ with multiplicity
  at most five. Failure of A < M₅¹⁰⁰⁰ forces X³² < H¹⁰⁰ < X³⁵.
  Write U = YH+1 and V = XH+1. Positive integers D,J,K,C,F then satisfy
  DU = (H−1)JC⁶ and DV = (H+1)KF⁶, with (JK)¹⁰ < H.
  JK cannot be a square and J²K cannot be a cube. For T ≥ 3456 the
  number of such exceptional primes above a fixed threshold with
  T < H ≤ 2T has fourth power at most 8192T. This estimates the count
  by the multiplier, which can be much larger than the prime.

* [A211384BridgeRatio](A211384BridgeRatio.lean) and
  [A211384BridgeSource](A211384BridgeSource.lean) force large common
  divisors of the two quotients at each vanishing discrepancy for
  polynomially bounded H and constrain where the missing prime powers
  enter the terms at divisor indices.
* [A211384BridgeCubic](A211384BridgeCubic.lean) proves that A ≥ M₅²⁰⁰⁰⁰
  implies |2vX − uH³| > mH² whenever 1 ≤ u,v ≤ m and m¹⁰⁰ ≤ H.
  [A211384BridgeRelations](A211384BridgeRelations.lean) proves the
  intermediate separation and further square and cube restrictions.
* [A211384ABCPairs](../A211384ABCPairs.lean) treats bounded H when
  q = (p+1)/2 is prime. Either a(q)² < H²(Y/a(q−1))³ or the product
  of primes outside XY appearing exactly once in AB exceeds A^(1/7).
* [A211384ABCPellFive](../A211384ABCPellFive.lean) extends the analysis
  for p+1 = 2q with q prime to polynomially bounded H. Under the
  explicit size condition on a(q), either A < M₁^145 or the descent
  stops at one of five depths. For bounded H only four depths remain.
* [A211384BridgeEarly](A211384BridgeEarly.lean) bounds all square
  divisors in the inherited terms and multiplier when the product of
  primes of multiplicity at most five outside XY is small. In this
  range the multiplier H determines the prime p.
* [A211384ABCPellConclusion](../A211384ABCPellConclusion.lean)
  removes all the stopping cases for bounded H. The size condition
  and the alternative of a large product of simple primes remain.
* [A211384BridgeBilateral](A211384BridgeBilateral.lean) and
  [A211384BridgeShifts](A211384BridgeShifts.lean) show that the
  multiplicity-five exception forces a large product of primes of
  multiplicity exactly six on each side. These primes have small
  overlap with the fixed shifts mH±n when m and n are distinct.
* [A211384ABCPellGapConclusion](../A211384ABCPellGapConclusion.lean)
  handles composite half-indices too. It makes explicit the effect of
  the step size at q and the increase of the multiplier at 2q.

These are necessary conditions. They do not exclude every prime square.

## Rebuild

Use Python 3.9 or newer, a local [Mathlib v4.36.0 source tree](https://github.com/leanprover-community/mathlib4/tree/v4.36.0),
and the [OpenAI Math Lean project at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
with its pinned Lean 4.34.1 and Mathlib. From the latter project's
`lean` directory, set `research` to the absolute path of this directory's
parent and `mathlib436` to the absolute path of the v4.36.0 source tree.

```sh
lake build OAI.NumberTheory.ABC.Effective.Main
out=$(mktemp -d)
python3 "$research/bridge434/prepare.py" --mathlib "$mathlib436" --output "$out"
lake env python3 "$research/bridge434/build.py" --output "$out"
```

Use a fresh output directory for each check. The scripts leave the
source trees alone. The build prints the axiom reports and writes
a log beside every generated Lean file. Pass `--jobs 1` to the build
script for lower peak memory use. To compare generated sources
without writing, repeat the preparation command with `--check`.

The generator checks SHA-256 hashes before adapting four
Apache-2.0 Mathlib files from v4.36.0, retaining their notices.
It supplies two small compatibility lemmas, adapts the imports,
and reuses `A211384ABCSequence` for the combined argument. The
[research notes](../A211384Results.md) describe the standalone proofs.
