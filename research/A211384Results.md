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
| [MillionChecked](A211384MillionChecked.lean), `A211384Million.bounded`, `square` | The conjecture holds through 1000000. Among primes p ≤ 1000, p² gives a unit step exactly when p = 5. |
| [Extended](A211384Extended.lean) with [generated certificates](extend211384.py), `A211384Extended.checked`, `square` | The conjecture holds through 2250000. Among primes p ≤ 1500, p² gives a unit step exactly when p = 5. |
| [GreedyConclusion](A211384GreedyConclusion.lean), `A211384GreedyTable.Fifth.finite_claim`, `descent_iff` | The statement with both directions holds through 5000000. The full conjecture is equivalent to proving `Earlier n` from `Bad n` for n>5000000. |
| [GreedyCompositePower](A211384GreedyCompositePower.lean), `composite_power` | For composite d≤10000 and k≥2, a bad dᵏ requires either d even and 4∤k, or d=3481 and k coprime to six. For even d≤2236 and even k only 822 and 1998 remain. |
| [GreedyFive](A211384GreedyFive.lean), `A211384GreedyTable.Fifth.bounded`, `composite_gap` | No counterexample through **5000000**. At every composite index from 170 through 5000000 the increment is at least seven. |
| [GreedyFive](A211384GreedyFive.lean), `growth`, `square` | For 26≤q≤2500000, 8a(2q)≤a(q−1)². Thus in this range a bad prime square p² with 2q=p+1 forces the strict budget inequality a(q−1)<budget(q,H,r) below. |
| [GreedyFive](A211384GreedyFive.lean), `powers`, `remaining` | At pᵏ for **every odd prime p<59 and every k≥2**, the step is one exactly at 5². Among odd primes p<179 the only bases left for a bad power are 59, 83 and 107. |
| [GreedyBaseLists](A211384GreedyBaseLists.lean), `A211384GreedyTable.Fifth.restrict` | For primes p≤2236 and k≥3, a unit at pᵏ with **60∣k or 72∣k** requires p=733. For 90∣k only 733 and 1187 survive. For 24∣k add 1297, and for 36∣k add 1987 to those two. |
| [ResidueBound](A211384ResidueBound.lean) with [generated certificates](residue211384.py), `A211384ResidueBound.checked`, `strict` | Every odd prime p ≤ 2250000 gives a(p)² < a(p²). At a unit step with 1000 < p ≤ 2250000, a(p)⁵ < a(p²)². If also p ≤ 1125000, then a(p)³ < a(p²). |
| [MillionPrime](A211384MillionPrime.lean), `prime_lower`, `floor`, `even_lower` | For primes p ≡ 11 mod 12 with a(p)=4ʲ, p ≥ 1000151 and j ≥ 451. A composite unit step at n ≥ 26 with a(n) an even prime power requires n ≥ 3000906068403. |
| [FourCheck](A211384FourCheck.lean) with [generated certificates](crossings211384.py), `A211384FourCheck.strict` | Every odd prime p ≤ 7500000 gives a(p)² < a(p²). No assumption on the factorization of a(p²) or its increment is required. |
| [SquareBound](A211384SquareBound.lean), `no_square_factor`, `squarefree` | For any n, if a(n) is a prime power and p² divides n with p prime then p > 500000. Hence all indices of prime-power terms through 250000000000 are squarefree. |
| [SquareBound](A211384SquareBound.lean), `strict`, `exponent` | For odd primes p ≤ 500000, a(p)² < a(p²). At a unit step with 1000 < p ≤ 500000, the equality a(p²)=a(p)ᵐ forces m > 256. |
| [SquareCubic](A211384SquareCubic.lean), `A211384SquareBound.cubic` | For every prime 500 < p ≤ 144900, a(p)³ < a(p²−1). |

[CompositeExtended](A211384CompositeExtended.lean) uses this same table to
prove an infinite family. For any odd prime p < 47 and every k ≥ 2,
the step at pᵏ is a unit step exactly when p=5 and k=2. For odd p ≤ 1500
and arbitrary k ≥ 3, at most 57 prime bases survive.
[CompositePeriods](A211384CompositePeriods.lean) also covers p=2.
Among all primes p ≤ 1500 with k≥3, the counts of possible bases
for 2, 3, 6, 12, 18 and 72 dividing k are at most 15, 23, 7, 4, 2 and 1
respectively. For 72 dividing k the sole remaining base is 733.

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

[CompositeProduct](A211384CompositeProduct.lean) removes the prime-power
term hypothesis in the product bound for odd unit steps whenever every
prime p dividing n has p−1 dividing n−1. In particular a(p)ᵏ ≤ a(pᵏ)
at any unit step with odd prime base. Even without a unit step,
[CompositeCube](A211384CompositeCube.lean) gives
a(p)⁵ ≤ a(p)a(p²)² ≤ a(p³)² at every odd prime. The proof uses the
terms at p²(p−1) and p(p²−1). The two gcds lost in forming the products
are coprime and both divide the rounding gap at p².

[CompositePower](A211384CompositePower.lean) improves the product bound for
every sufficiently large prime p, uniformly for k ≥ 1. A unit step at
p^(k+1) gives a(p^(k+1)) ≥ a(p)(a(p)−1+t)ᵏ whenever 0 < tᵏ ≤ a(p).
The successive quotients are a(p)−1 plus positive integers whose product
is 1 modulo a(p)−1. If that product equals 1, a(p²) = a(p)².

At p³ write X=a(p), Y=X−1 and Φ=p²+p+1. For sufficiently large primes p,
[CompositeImproved](A211384CompositeImproved.lean) gives a further test
at a unit step. For any T≥5 with T⁵≤Y, if a(p³) ≤ X²(Y+⌊T³/32⌋), then
Φ is composite and both its increment and the lcm of its proper-divisor
terms exceed T. This uses [divisibility at two earlier indices](A211384CompositeTop.lean),
a [resultant](A211384CompositeResultant.lean), a [sharper estimate](A211384CompositeSharp.lean)
and [bounds on the quotients](A211384CompositePhi.lean).

At p⁴, [Quartic](A211384ABCQuartic.lean) gives a(p⁴)>X³(Y+⌊√Y⌋)
at a unit step whenever p is an odd prime with a(p²)>X². If the three
successive quotients after X are Y+g, Y+w and Y+z, at least one of
wz, g² and g(w+z) exceeds Y. For 1<g≤Y the second modulus is
a(p²−1)=Y(Y+g+1). After dividing gwz−1 by Y, the remainder of the
unit-step equation modulo Y+g+1 gives the obstruction.

For every sufficiently large prime p and **all** even exponents k+2≥4,
[EvenGap](A211384ABCEvenGap.lean) proves that a unit step implies
a(p^(k+2)) > X^(k+1)(Y+M) whenever (k+1)Mᵏ ≤ Y. The
[polynomial estimate](A211384ABCEvenList.lean) uses the same second
modulus and a divided difference of the product of the last k quotients.

For odd primes p ≤ q ≤ Qp with q sufficiently large and Q^1601 ≤ q,
[CompositeWindow](A211384CompositeWindow.lean) shows that a unit step at
pq with p−1 dividing q−1 forces a(pq) ≥ (2a(p)−1)a(q). More generally
if a(p) and a(q−1) are coprime, or a(q) and a(p−1) are coprime, then
a(pq) ≥ a(p)a(q) + lcm(a(p),a(q))a(d) for every common divisor d of
p−1 and q−1.

When p < q and p−1 divides q−1, [CompositeMixed](A211384CompositeMixed.lean)
gives a(pq) ≥ a(p)(a(p−1)+⌊√a(p)⌋)² under the same size conditions.
Writing g=gcd(a(p),a(q)), the proof uses the spacing of the two
coprime quotients and g+a(p)/g ≥ 2⌊√a(p)⌋.

### Prime factors on opposite sides

Let p and q be odd primes dividing n and n−1 respectively at a unit step.
Write a(n)=a(p)U, a(n−1)=a(q)V, Y=a(p−1), R=a(q−1) and G=gcd(Y,R).
[TwoPrimes](A211384ABCTwoPrimes.lean) shows U≡V+1 modulo G. Suppose
n=kp and n−1=(k−1)q with k≥2. [CommonIndex](A211384ABCCommonIndex.lean)
gives either (R−Y)V ≥ G(Y+1)+Y with U ≥ V+1+G, or all the following
identities hold simultaneously.

* U=V+1, Y=GV and R=GU.
* C=a(n−k)=lcm(Y,R), a(n)=C+U and a(n−1)=C+V.
* a(k) divides U and a(k−1) divides V.

For U=V+1 put t=q−p, so p−1=(k−1)t and q−1=kt.
[CommonRange](A211384ABCCommonRange.lean) proves p<t^1601 for all
sufficiently large p. If a(n) is a prime power, [CommonPower](A211384ABCCommonPower.lean)
and [CommonCube](A211384ABCCommonCube.lean) give k coprime to 6, p ≡ 1
modulo 4 and a(p)=Uᵐ, a(q)=1+U+⋯+Uᵐ, a(n)=U^(m+1) for positive m
divisible by 3 and by gcd(a(t),a(k−1)).
[CommonSize](A211384ABCCommonSize.lean) then bounds this gcd by
150 p^(3/2). In particular gcd(t,k−1)ᴰ < p for every fixed positive D
and sufficiently large p.

### Greedy descent

[GreedyStep](A211384GreedyStep.lean) defines `Bad n` to mean a composite
unit step other than 10 and 25, and `Earlier n` to mean there is a strictly
smaller such step. Write M(i) for the lcm of terms at proper divisors of i.

* Suppose d ≥ 26 divides n, d+1 < n and both d−1 and d+1 divide n−1.
  Put X=a(d), Y=a(d−1), P=a(d+1), g=gcd(Y,P) and k=a(n−1)/lcm(Y,P).
  If n is bad and k M(d) M(d+1) < X+g, `descent` proves `Earlier n`.
  Indeed [GreedyMirror](A211384GreedyMirror.lean) gives
  k(X−Y)(P−X) ≡ g modulo X. Equality forces both increments to be one,
  so the even index among d and d+1 works.
* For p prime with p+1=2q, put X=a(p), Y=a(p−1), E=a(q), F=a(q−1),
  C=gcd(E,F), G=E−F and suppose a(p²−1)=Y(XH+1) with H positive.
  For 0<r<E with E dividing rY put D=r M(2q)/E. The threshold
  `budget q H r` is C D (D M(q) H + r(H+1) + C D² H).
  If q≥3 and F is at least this threshold, the
  [scaled congruence](A211384GreedyScaled.lean) and
  [transfer](A211384GreedyTransfer.lean) give positive d≤D and t with
  rY=E(F/C)t, r a(p+1)=rY+Ed and dtGH=tr(H+1)+Cd²H.
  Then H divides tr and dGH≤(d+1)r(H+1).
  For gcd(H,r)=1, [GreedyLarge](A211384GreedyLarge.lean) gives
  H≤r+(r+1)d. For r=1 and H≥4,
  [GreedySmall](A211384GreedySmall.lean) gives G=1.
  Consequently [GreedyHalf](A211384GreedyHalf.lean) proves
  `Earlier (p^2)` if q≥26 is composite, E divides Y, H≥4 and
  F≥`budget q H 1`.

[GreedyNormalize](A211384GreedyNormalize.lean) derives H>0 directly
from a bad prime square. Take r=E/gcd(E,Y), the
[least possible multiplier](A211384GreedyMissing.lean). Then r divides
XH+1 and is coprime to H. Under the same budget inequality,
[GreedyRoots](A211384GreedyRoots.lean) exchanges d with the second
root tG/C−d. Using the [smaller root](A211384GreedyRootBound.lean),
[GreedyCriterion](A211384GreedyCriterion.lean) proves descent to a
composite q≥26 if 2H>2r+(r+1)².

There is a stronger restriction. Since r is minimal, gcd(r,d)=1.
Writing f=F/C, the original divisibility a(p+1)∣Y(XH+1) gives
ft+d∣d(XH+1). Subtracting from the multiple of a(p+1) in
[GreedyCancel](A211384GreedyCancel.lean) gives r∣Cd²H, hence r∣C.
Now r divides both G and H+1. [GreedyReduce](A211384GreedyReduce.lean)
divides the equation by r and reuses the two roots.
[GreedyAbsolute](A211384GreedyAbsolute.lean) proves **H≤5**, r≤6 and
G≤4r whenever the budget inequality holds, even for composite q.
If H≥4 then G=C=r, giving descent for r=1 and composite q≥26.
[GreedyDenominators](A211384GreedyDenominators.lean) turns the roots
into positive integers D,L with 1/D+1/L=H/(H+1) and G∣L.
By [GreedyEgyptian](A211384GreedyEgyptian.lean) both are at most six.
[GreedyRatio](A211384GreedyRatio.lean) gives G²Y=S E F for S=D+L
with the following possibilities.

| H | S |
| --- | --- |
| 1 | 8 or 9 |
| 2 | 6 or 8 |
| 3 | 6 |
| 5 | 5 |

Suppose more generally p≥19 is prime, p∣n, p<n and p±1 both divide n−1.
Define H by a(n−1)=Y(XH+1), P=a(p+1), Q=P−Y, K=Y/F, W=P/E and
J=(K−W)QH−K(H+1). In the original square case under the budget,
[GreedyQuotient](A211384GreedyQuotient.lean) gives J=0.
[GreedyDefect](A211384GreedyDefect.lean) gives a congruence for J.
Without any budget, [GreedyLattice](A211384GreedyLattice.lean)
shows gcd(K P/gcd(P,Y), W Q) divides J, so J vanishes if its absolute
value is smaller than this gcd. In this case
[GreedyDirect](A211384GreedyDirect.lean) recovers D,L and
[GreedyAligned](A211384GreedyAligned.lean) recovers the same table.
By [GreedyLocation](A211384GreedyLocation.lean), H≤5 then forces n=p².
Indeed the next possible index is at least 8p(p−1), where the term
already exceeds the bound from H≤5.

For q≥26, [GreedyAlternative](A211384GreedyAlternative.lean) therefore
leaves a nonzero J, or the prime square with the displayed table.
When J=0 and q is composite, either q gives a smaller counterexample
or G is one of 2, 3, 4 and 6. [GreedyGrowth](A211384GreedyGrowth.lean)
shows that 8P≤F² excludes J=0 altogether. In the square case this
forces F below the budget. No general lower bound for J sufficient
to exclude all of the other cases has been proved.

### Descent from a block of greedy steps

Let n=kd be bad, k≥2 and d≥26 composite. Put j=k(d−1), X=a(d),
Y=a(d−1), G=X−Y, K=a(n)/X, L=a(j)/Y and let W be one plus the sum
of M(i) over j<i<n. The following results require no alignment of
the divisors of n and n−1.

* [GreedyEven](A211384GreedyEven.lean) treats halving.
  [GreedyBlock](A211384GreedyBlock.lean) proves descent to d for general
  k when W<2K and K M(d)≤Y+1. In particular, the second condition
  prevents a decrease in the quotient from L to K.
* [GreedyWindow](A211384GreedyWindow.lean) shows that T=a(n)−a(j)
  is in [k,W], is divisible by a(k) and equals LG modulo X.
  [GreedyPrefix](A211384GreedyPrefix.lean) proves descent to d
  when W<2L and LG≤X, using only earlier terms in the test.
  If n is the least bad index and W<X then T=LG mod X and
  T≥k+⌊(n−1)/2⌋−⌊j/2⌋. Indeed every intervening even index has
  increment at least two. These inequalities still allow large W or LG.

### Larger jumps without alignment

Write \(X=a(d), Y=a(d-1), K=Q_k(d), L=Q_k(d-1)\),
\(T=a(kd)-a(k(d-1))\), and \(W=1+\mathrm{cost}(k(d-1),k-1)\).
Let \(kd\) be bad with \(k\ge2,d\ge3\). Choose integers \(u>0\),
\(c,g\ge0\) with \(uX=cY+g\), and any common divisor \(b\) of
\(cK\) and \(uL\). The choice \(b=1\) always works.

If \(Kg<bY+uk\) and \(uW<bY+Kg\), the quotient difference
in \(uT=Kg+(cK-uL)Y\) must vanish. Hence \(cK=uL\),
\(uT=Kg\) and \(u\,a(k)\mid Kg\).
If also \(uW<2K\), then \(g=1\). In the case \(c=u\)
this gives descent to composite \(d\ge26\).
See [GreedyRatioWindow](A211384GreedyRatioWindow.lean)
and [GreedyRatioDescent](A211384GreedyRatioDescent.lean).

For \(X=cY+1\), even without the last bound, either \(K\ge Y+k\),
\(W\ge Y+K\), or \(K=T=a(k)t\) and \(L=c\,a(k)t\)
for some \(t>0\). There is no upper bound on \(c\).
For \(k=2\), \(K=2\), \(X=2Y+1\), the last possibility is
impossible and the recurrence forces \(M(2d-1)>Y\).
Thus \(2d-1\) cannot be a prime power.
See [GreedyDoubledStep](A211384GreedyDoubledStep.lean).

### Using both rounding constraints

[GreedySpacing](A211384GreedySpacing.lean) uses the congruences
x≡0 modulo M(n) and x≡1 modulo M(n−1). At a bad n, a(n) solves them
and any two distinct solutions are at least M(n)M(n−1) apart.

Start at a(i) for 26≤i<n. At each subsequent index j, round up to the
first multiple of M(j) at least one above the previous value if j is
prime and at least two above otherwise. Denote the resulting value at
n−1 by B. Keep the original proper-divisor terms for every M(j).
Write U for a(i)+1 plus the sum of M(j) over i<j<n. If some solution x
satisfies x≤B and U<x+M(n)M(n−1), then
[GreedyBarrier](A211384GreedyBarrier.lean) gives descent, and
[GreedyLocate](A211384GreedyLocate.lean) finds a bad j in (i,n)
with the modified sequence agreeing with a up to j−1. A least bad n
would have B=a(n−1), so the missing part is to force a solution in
the stated range.

Use the notation of the block argument above, and set R=M(n)/X and
t=L mod R. Then R divides K. [GreedyDivide](A211384GreedyDivide.lean)
and [GreedyRemainder](A211384GreedyRemainder.lean) give a sharper
test. If W<(R−t)X+2L and LG<tX+k, there is a smaller bad index.
Indeed either K+t≤L, so LG≥tX+T, or K≥L+R−t, so W≥(R−t)X+LG.
Independently, W≤X and LG<X+k force K=L, T=LG and M(n−1)∣LX−1.

Suppose n=kd and n−1=(k−1)q. Put U=a(n−k)/a(q−1),
V=a(n−1)/a(q), D=a(q)−a(q−1). By
[GreedyShared](A211384GreedyShared.lean) and
[GreedyFork](A211384GreedyFork.lean), L≤K, V≤U and UD+1<2L imply
descent to composite d≥26. When q is prime, at a least bad n either
K<L and LG≥X+k, or U<V and W≥a(q)+U+1. The proof uses U<L, since
q>d and both quotients have numerator a(n−k).

### Comparing the earlier increments

Keep n=kd, n−1=(k−1)q, k≥2, d≥26, n bad. Write Y=a(d−1),
R=a(q−1), G=a(d)−Y, D=a(q)−R, C=a(n−k), L=C/Y and U=C/R.
As above W is one plus the sum of M(i) over n−k<i<n. Suppose

* LG<a(d)+k, and
* W<a(q)+UD+1.

Then [GreedyJumpAlternative](A211384GreedyJumpAlternative.lean)
gives **LG=UD+1** or **UD+1≥LG+a(d)**. In the latter case the
excess over LG is either exactly a(d) or at least min(2a(d),a(q)).
The proof bounds the two quotient changes in opposite directions.

If d or q is composite, [GreedyDirection](A211384GreedyDirection.lean)
gives descent whenever D≤G. If UD+1<LG+a(d), then
[GreedyClose](A211384GreedyClose.lean), `close_split`, forces descent
or all the following conditions at once.

* G<D, gcd(G,D)=gcd(L,U)=1 and LG=UD+1.
* RG=YD+gcd(Y,R), equivalently a(d)R=a(q)Y+gcd(Y,R).

This uses [GreedySlope](A211384GreedySlope.lean) and
[GreedyCountGap](A211384GreedyCountGap.lean). In particular C=lcm(Y,R)
by [GreedyResiduals](A211384GreedyResiduals.lean). The bounds do not
cover all possible k, d and q.

### Descent with unrelated index quotients

Let n=kp be bad with n−1=lq, U=a(n)/a(p), V=a(n−1)/a(q),
p≥3 prime and q≥26 composite. Either of the following forces **Bad q**.

* If k>l≥2, assume W<a(p−1)+U, V M(q)<a(q−1)+l and U<2V+k−l,
  with W the previous block bound for k,p.
  [GlobalTransfer](A211384GlobalTransfer.lean) gives
  U≥V(a(q)−a(q−1))+k−l, and also gives sharper tests using the
  nearest possible changes in each quotient.
* Assume U≤2V and V M(q)+1<gcd(a(p−1),a(q−1))+U.
  [GlobalModulus](A211384GlobalModulus.lean) uses agreement of the
  two weighted increases modulo the gcd. Its more general test
  allows arbitrary earlier indices y≤p and z<q.

### Running the recurrence backwards

For a bad n and a proposed value x of a(n), start at index n−1
with the singleton [x−1,x−1]. To go from [L,U] at j to j−1, take
[L−M(j),U−r(j)] and round both ends inward to multiples of M(j−1).
Here r(j) is one at primes and two elsewhere and subtraction is
truncated at zero. Write [L(x,t),U(x,t)] for the result after t steps.

* [GreedyReverse](A211384GreedyReverse.lean) and
  [GreedyRewind](A211384GreedyRewind.lean) prove that if x=a(n) and
  a(n−1−t) is outside the interval, there is a bad index strictly
  between n−1−t and n, for n>25+t.
* [GreedyRanges](A211384GreedyRanges.lean) allows an entire range of
  initial values and compares the result to forward bounds from i≥26.
  [GreedyCover](A211384GreedyCover.lean) combines any number of such
  tests. One can discard the open interval (x,x+P) whenever x solves
  the two rounding congruences above, with P=M(n)M(n−1).
* [GreedyBackOrder](A211384GreedyBackOrder.lean) proves that a strict
  discrepancy on either side persists on moving backwards.
  [GreedySingleSplit](A211384GreedySingleSplit.lean) shows one split
  suffices when solutions x,x+P strictly bracket a(n−1)+1.
  This last hypothesis already excludes a unit step at n.
* [GreedyTwoBounds](A211384GreedyTwoBounds.lean), `gap_descent`,
  needs only a solution x and two inequalities using earlier terms.
  If U(x,t)<a(n−1−t) and a(n−1−u)<L(x+P,u), then there is a bad index
  in (n−1−t,n). Here n>25+max(t,u) and the two depths are independent.
  This gives a sufficient test. Proving that appropriate x,t,u always
  exist at a counterexample remains open.

### Crossing to the right of a unit step

Suppose d≥25, d+1<n, d∣n and d+1∣n−1 with d+1 composite. Write
X=a(d), P=a(d+1), E=P−X. If n is bad, at n+d both X and P divide
the term and they are coprime. By [GreedyForward](A211384GreedyForward.lean)
either d+1 gives a smaller bad index and a(n+d)=a(n)+X, or
a(n+d)=a(n)+Xs with Es=Pr+1 for positive r. Thus in the latter
case the sum of M(j) over n<j≤n+d is at least X(P+1)/E.

At a least bad prime square n=p² with p≥25 take d=p,
Y=X−1, H defined by a(n−1)=Y(XH+1), z=a(n+p)/(XP).
[GreedyCrossing](A211384GreedyCrossing.lean) and
[GreedyRight](A211384GreedyRight.lean) give

* YH+1+s=Pz and (E+1)(EH−1)+PEz=Pr+PEH.
* For a(n)=X², P divides E²−1 and s=E+P(z−1).

### Descent to a smaller product

Let q<p be odd primes with q−1 dividing p−1. If p divides n, q divides
n−1 and qp<n, at a least bad n one has **a(qp) ≥ 2a(q)a(p)**.
[GreedyProduct](A211384GreedyProduct.lean) uses the argument of
[SquareRatios](A211384SquareRatios.lean) for equality with the single
product. The step at qp would then be a unit step.
[GreedyProducts](A211384GreedyProducts.lean) uses coprimality to force
the next multiple or more.

For a least bad prime square p², assume p≥25 and q divides p+1.
Write E=a(q), X=a(p), P=a(p+1), Y=X−1. With H,z as above,
[GreedySide](A211384GreedySide.lean) gives m≥2 with a(qp)=mEX,
mE+p−1−q≤YH, and mEr=Pz for an integer r≥(p+1)/q.
If p+1=2q and a(p²)=X² then [GreedyDouble](A211384GreedyDouble.lean)
gives m<K=Y/F, F=a(q−1), and mr=Lz where L=P/E.

Assume in addition K≤L and K≤E. Set Z=a(p+2), D=Z−P,
d=Z/gcd(Z,F) and C=D−1+(L−K)E. The factorization
qp−1=(q−1)(p+2) gives a(qp)−a(qp−1)=m+Fℓ for some ℓ≥0
by [GreedyOffset](A211384GreedyOffset.lean).
Since 3 divides p+2, one has D≥2. Then d divides mC+ℓ and
M(qp)≥m+F max(0,d−mC). See [GreedyLower](A211384GreedyLower.lean),
[GreedyThird](A211384GreedyThird.lean) and
[GreedyTest](A211384GreedyTest.lean). The case d≤mC leaves only
the lower bound m.

### Two quotients at an exact square

Suppose p+1=2q with p,q prime, q≥5, p² bad and a(p²)=a(p)².
Write E=a(q), F=E−1, K=a(p−1)/F, L=a(p+1)/E and D=a(p+1)−a(p).
Then LE+K=KE+1+D, LE divides D²−1, 2≤D≤3E and 3 divides L and D+1.
See [GreedySystem](A211384GreedySystem.lean).

* If L=K+2<2E, [GreedyOrbit](A211384GreedyOrbit.lean) gives an integer
  P with L²+4E²−PLE−6L−12E+8=0. When P is even, L is even and
  (L/2,E) are consecutive values of the recurrence b(i+2)=(P/2)b(i+1)+3−b(i)
  starting at b(0)=0 and b(1)=1 or 2. This is a descent on integer
  solutions in [GreedyQuadratic](A211384GreedyQuadratic.lean).
  If P is odd and L even, [GreedyParity](A211384GreedyParity.lean) forces
  2^(t+2)∣L iff 2^t∣F for every t≥0. In particular 2∣L and 16∤L force
  the recurrence case by [GreedyBranch](A211384GreedyBranch.lean).
* If q−1∣d∣p²−1 and 3∣a(d)/F then 3∣K by
  [GreedyGain](A211384GreedyGain.lean) and [GreedyThree](A211384GreedyThree.lean).
  This includes d=p−1 when 3∣K is already known.
  [GreedyClassify](A211384GreedyClassify.lean) forces D²=LE+1 and one of
  three possibilities. Either K=L=E+2, K=9E=L+6, or K=L+3 with
  (2D−E)²+8E=13E²+4. In this third case,
  [GreedySplit](A211384GreedySplit.lean) and
  [GreedyBalanced](A211384GreedyBalanced.lean) force E=rs with coprime
  1<r<s<2r and 3s²+4=3r²+4E, excluding every prime power.
* **Without assuming the factor of three**, suppose q≥32 and E is a
  prime power. Then [GreedyRoute](A211384GreedyRoute.lean),
  `half_power_descent`, gives a smaller bad index unless K=L=E+2 or
  K=9E=L+6. Indeed minimality gives K≥3 by the smaller product qp.
  Since E is odd and divides a(p)²−1 it divides K or K−2.
  [GreedyForce](A211384GreedyForce.lean) then forces 3∣K.
  In both remaining cases a(p+1)>a(q)². A general upper bound in
  the opposite direction would suffice here.

### A forced jump in the half interval

Continue with the prime-power half term, q≥32 and no smaller bad index.
Write j=q−1, b=pj, X=a(p), Y=X−1, x=a(b), y=a(b+j).
[GreedyTail](A211384GreedyTail.lean), `tail_descent`, gives either
**y≥x+FX** or all the following conditions.

* For D=E+1 or D=3E−1, x=(D−2)X, y=(D−1)Y and y−x=D(D−2).
  Indeed [GreedyRectangle](A211384GreedyRectangle.lean) factors x=cFX,
  y=dY using the terms at twice the endpoints. With w=1 or 3,
  D=wF+2, K=w(D+1), one has Y=(D+1)(D−2) and
  a(p+1)=(D+1)(D−1) dividing dY. Thus d=(D−1)t for a divisor t of D.
  [GreedyDiagonal](A211384GreedyDiagonal.lean) forces either c<wt
  or c=w and t=1, yielding the alternatives in
  [GreedyEndpoints](A211384GreedyEndpoints.lean).
* The quotient a(2i)/a(i) drops from D+1 to D in the interval.
  By [GreedyCliff](A211384GreedyCliff.lean), every a(i) lies within
  D−2 of x or y. [GreedyPoint](A211384GreedyPoint.lean) forces
  b<n≤b+j with M(n)≥a(n)−a(n−1)≥(D−2)².
* [GreedyRightTail](A211384GreedyRightTail.lean) gives a(2i)=D a(i),
  3∣a(i) and i composite for all n≤i≤b+j. Thus the jump must come
  after every prime in the interval. The size and location restrictions
  still allow n=b+j.

In the second case, write D=a(p+1)−X. For every odd s≥3 with s²<p,
the index (p²−s²)/2 is a multiple of both p−s and p+s.
[GreedyReflect](A211384GreedyReflect.lean) places its term z in
x<z<x+D−2 or y−(D−2)≤z<y. Write U=a(p−s), V=a(p+s).
Since V>X+D and y=(D−2)(X+D), [GreedyLcm](A211384GreedyLcm.lean)
forces **U<(D−2)gcd(U,V)** for every such s.

At s=3 the two allowed intervals impose
**a(p)−a(p−3)≥D** and **a(p+3)−a(p+1)≥D+3** by
[GreedySides](A211384GreedySides.lean), [GreedyUpper](A211384GreedyUpper.lean)
and [GreedyReflectedPair](A211384GreedyReflectedPair.lean). Here
4 divides a(p+2), while a(p+1)=D²−1 is 3 modulo 4. Minimality excludes
a(p+2)=a(p+1)+1. See [GreedyOffsets](A211384GreedyOffsets.lean),
`offset_descent`, for the combined necessary conditions.

### A second block before a unit step

At a least bad n, [GreedyMesh](A211384GreedyMesh.lean) shows that, for
every 26≤i<n, the difference T=a(n)−a(i) is a multiple of gcd(M(n),M(i))
and T−1 is a multiple of gcd(M(n−1),M(i)). The two divisors are coprime.
The block estimates bound T on both sides.

Suppose d≥26, 3d≤n, d∣n and d−1∣n−1. Put X=a(d), Y=a(d−1),
j=n−2d+1 and g=a(j)−a(j−1). Both progressions pass through n−d.
[GreedyShift](A211384GreedyShift.lean) and [GreedyRepeat](A211384GreedyRepeat.lean)
give positive integers u,v,r,s with

* S=a(n)−a(n−d)=uX=vY+1,
* R=a(n−d)−a(j−1)=rX=sY+g,
* r≡gu modulo Y and s≡gv modulo X.

Thus [GreedySecondDescent](A211384GreedySecondDescent.lean) gives a
**strictly smaller counterexample at j** unless R≥2S or XY+R≤M(j)S.
In particular R<2X and M(j)(cost(n−d,d−1)+1)≤XY suffice. When d is prime, R<2X alone
suffices by [GreedyOnce](A211384GreedyOnce.lean), since X=Y+1.

### The preceding composite square

For a least bad n=p² with p prime and p≥26 take d=p, so j=(p−1)².
Write Z=a(2(p−1))/Y and a(n−1)=Y(XH+1).
[GreedyOverlap](A211384GreedyOverlap.lean) uses 2(p−1)∣gcd(j,n−1).
[GreedyTwoSquares](A211384GreedyTwoSquares.lean) gives a(n−p)=XYc
with 1≤c≤H, r≥2 and **Z∣sH+c**. Either g=r=s, g≥Y+r with s<r,
or r≥Y+g with r<s. No additional assumption on a(n) is required.

If a(n)=X² then H=c=1. In this case [GreedyPreceding](A211384GreedyPreceding.lean)
gives s≤r<Y and
**Y²−a((p−1)²)=Y(s−1)≥Y(Z−2)**.
Thus if a((p−1)²)≥Y² at such a least bad square, equality is necessary,
Z=2 and the increment at (p−1)² is at least Y+2.
[GreedyDichotomy](A211384GreedyDichotomy.lean), `earlier_square`, proves
descent if a((p−1)²)≥Y² and either this inequality is strict, Z>2 or
M(j)≤Y+1. No uniform lower bound of Y² for the preceding square is known here.

Write U=a(p−2). [GreedyPenultimate](A211384GreedyPenultimate.lean) shows
U/gcd(U,X) divides Y−r. Thus if gcd(U,X)=1 and Y<2U then r=Y−U,
a(p(p−2))=XU and Z≤X−U. In this case
[GreedyDoubleFactor](A211384GreedyDoubleFactor.lean) shows either

* g=Y−U, a((p−1)²)=Y(U+1) and Z∣U+1, or
* g≥2Y−U and a((p−1)²)≥Y(U+2).

Independently at an exact square with p prime, p≥5, let B=a(2p)/X.
[GreedyDoubling](A211384GreedyDoubling.lean) gives 3∣B, B∣Y, Z∣Y+2
and **Z<B**. If the jump at 2p−1 is smaller than Z, in particular if
2p−1 is prime, [GreedyDoubleGap](A211384GreedyDoubleGap.lean) forces
B−Z=1 or 2. For arbitrary bad prime squares,
[GreedyDoubleGeneral](A211384GreedyDoubleGeneral.lean) gives
B∣Yc, Z∣XH+1 and gcd(B,Z)∣c(H+1).

### Descent along a chain of powers

Let n=dᵏm be bad, d≥2, m≥1, k≥1 and d−1∣n−1. Put Y=a(d−1).
For 0≤i<k write zᵢ=a(dⁱ⁺¹m)/a(dⁱm)−Y. Then each zᵢ is strictly
positive by [GreedyFactorChain](A211384GreedyFactorChain.lean). The
proof uses a(dⁱm) coprime to Y and both dividing a((d−1)dⁱm).
The product C=a(m)∏zᵢ equals 1 modulo Y. If C≤Y then m=1 and
a(d)=Y+1. For composite d≥26 and k≥2 this proves strict descent to d
by [GreedyChainDescent](A211384GreedyChainDescent.lean). No primality
condition on the terms is needed.

At a least bad n=d² with d composite and d≥26, let g=a(d)−Y. Then
a(n)=a(d)(Y+w) for some w with gw≥Y+1. In particular g²≤Y implies
a(d)²<a(n) by [GreedySquared](A211384GreedySquared.lean).

At a least bad n=p⁴ with p prime, p≥7, put X=a(p), Y=X−1, A=a(p²),
B=a(p²−1) and g=A−B. By [GreedySquareWidth](A211384GreedySquareWidth.lean)
and [GreedyResidueShape](A211384GreedyResidueShape.lean), 1<g<Y,
g²<B and A=X(Yl+g), B=Y(Xl+g) for a positive l. This yields
a(p⁴)≥A(A+2) by [GreedyQuartic](A211384GreedyQuartic.lean).
In fact [GreedyQuarticSharp](A211384GreedyQuarticSharp.lean) gives
**a(p⁴)≥A(A+Xl+3)**. Indeed a(p⁴)=A(B+w) for some w with
gw≥B+1 and gw≡1 modulo B, so w≥Y+Xl+2.

For arbitrary composite d≥26, let Y=a(d−1), g=a(d)−Y. If dᵏ is
least bad with k≥2, [GreedyMeans](A211384GreedyMeans.lean) and
[GreedyPowerMean](A211384GreedyPowerMean.lean) give

* a(dᵏ)≥(Y+t)ᵏ whenever t>0 and tᵏ≤Y+1,
* a(dᵏ)≥a(d)(Y+t)^(k−1) whenever t>0 and g(t^(k−1)−1)≤Y.

The second bound uses the first offset separately. For a least bad
p^(2k) with p≥7 prime and k≥2, put d=p². By
[GreedyHigher](A211384GreedyHigher.lean) the second bound holds
whenever t>0 and t^(k−1)≤a(p)+3.

### Arbitrary divisors on opposite sides

Let n be bad, d∣n and e∣n−1, write X=a(d), Y=a(e), and take
a common multiple i of d,e with 2≤i<n−1 or j with n<j.
[GreedyCrossPair](A211384GreedyCrossPair.lean),
[GreedyCrossRight](A211384GreedyCrossRight.lean) and
[GreedyFlank](A211384GreedyFlank.lean) give two tests.

* If d>e, d≥26 and (X−Y)(cost(i,n−1−i)+1)<X(Y+1), then d=e+1,
  a(n)=a(i)+X and d gives a unit step. If d is composite this is descent.
* If d<e, 26≤e<n and (Y−X)(cost(n,j−n)+1)<Y(X+1), then e=d+1,
  a(j)=a(n)+X and e gives a unit step. If e is composite this is descent.

[GreedyNested](A211384GreedyNested.lean) gives a separate bound when
a divisor of n−d exceeds a divisor of n−1, and
[GreedySpaced](A211384GreedySpaced.lean) handles the left test at d=e+1.

For d>e, [GreedyCrossLift](A211384GreedyCrossLift.lean) gives
a(dx)≥a(x)(Y+1) at every positive divisor x of n. More generally
take 2≤y<d with e∣y. By [GreedyLocalInverse](A211384GreedyLocalInverse.lean),
a(n)−a(i)=Xu with u positive and (X−a(y))u≡1 modulo Y.
If (X−a(y))(a(n)−a(i))<X(Y+1) then u=1, d=y+1 and the step at d
is one. [GreedyLocalDescent](A211384GreedyLocalDescent.lean) gives
strict descent for d composite and d≥26 with the two differences
replaced by their greedy upper bounds. This size condition can fail.

### Descent from the product of two increments

Let \(x,y\) divide a bad \(n\), with \(2\le x\le y\), \(xy\le n\)
and \(y\ge26\) composite. Write \(X=a(x)\), \(Y=a(y)\), \(D,E\)
for their increments, \(C=\gcd(X,Y)\) and \(H=a(n)/\mathrm{lcm}(X,Y)\).
Take any common divisor \(b\) of the three predecessor terms at
\(x-1,y-1,n-1\). One always has the choice \(b=1\).

Under \(DEH<C+b\), either \(y\) is an earlier bad index or all four
bounds \(EX\le Y\), \(CE<Y\), \(DE^2<Y\), \(bDE<X\) hold.
For \(E\ge2\) the term \(Y\) also has coprime divisors \(u\ge E\)
and \(v>E\). In particular, for \(x\ge3\), the sufficient condition
\(M(x)M(y)H<C+b\) gives descent when \(Y<2X\) or \(Y\) is a prime
power. The prime power test also works with \(x>y\).
These tests require no divisibility relations among the three indices
\(x-1,y-1,n-1\). See `short_restrictions`, `small_product_split`, `near_descent` and `power_corner_descent`.

[GlobalUnbalanced](A211384GlobalUnbalanced.lean) strengthens the
prime power test. Under \(DEH<C+b\), any prime power \(p^m\mid Y\)
satisfies \(p^mE\le Y\). Thus \(E\) is at most the cofactor of
every prime power dividing \(Y\).

### Consecutive term quotients force consecutive index quotients

Let n be bad and 2≤p<q, with no primality assumption.

* If n=kp, n−1=lq and a(n)/a(p)=a(n−1)/a(q)+1, then **k=l+1**.
  In fact lcm(x,y)≥n for every p≤x<y≤q.
  [AdjacentWidth](A211384AdjacentWidth.lean) and [AdjacentAlign](A211384AdjacentAlign.lean)
  give the odd prime case. [AdjacentPack](A211384AdjacentPack.lean) and
  [AdjacentGap](A211384AdjacentGap.lean) prove the more general inequality
  a(n)/a(p)−a(n−1)/a(q)≥d+1 if the interval contains d+1 consecutive
  positive multiples mu,…,(m+d)u with (m+d−1)(m+d)u<n.
  [AdjacentAny](A211384AdjacentAny.lean) uses u=⌈(q−p)/2⌉ to force d≥1
  whenever k≥l+2.
* Moreover, if p≥3 and p gives a unit step then q gives a unit step.
  Thus a composite q≥26 gives **strict descent to q**. This combines
  [ScaleTransfer](A211384ScaleTransfer.lean) with the alignment in
  [AdjacentBoth](A211384AdjacentBoth.lean), `transfer`.
* Conversely, for n=kq, n−1=lp with k≥2, if a(n−1)/a(p)=a(n)/a(q)+1,
  then **l=k+1**. [AdjacentReverse](A211384AdjacentReverse.lean) and
  [AdjacentSquare](A211384AdjacentSquare.lean) handle a positive common
  multiple below n−1. It forces q=p+1, n=q² and a(n)=a(q)².
  [AdjacentBoth](A211384AdjacentBoth.lean) also treats both boundary indices.
  [ScaleReverse](A211384ScaleReverse.lean) excludes two odd primes.
  At a least bad index, p an odd prime and q≥26 force the increase in
  the k+1 steps ending at n−1 to be at least a(p)+a(n)/a(q).
  If p≥25 and q+1 is prime then q itself is bad.

In the first orientation write V=a(n−1)/a(q).
[AdjacentPlateau](A211384AdjacentPlateau.lean) shows that once a(li)=Va(i)
in [p,q], equality persists to q. It holds throughout when V=a(l).
At any prime j in (p,q], no term strictly between indices l(j−1) and
lj is divisible by V in this case. [AdjacentAvoid](A211384AdjacentAvoid.lean)
excludes j≡11 modulo 21 when l=2. [AdjacentTable](A211384AdjacentTable.lean)
gives a forbidden coprime residue for every 2≤l≤1185 with a(l+1)=a(l)+1.
These arguments leave larger quotient gaps and aligned pairs without a
contradiction or smaller unit step.

### Lower bounds for the difference of the quotients

Suppose n=kp is bad, n−1=lq, 0<p<q, U=a(n)/a(p), V=a(n−1)/a(q).
[AdjacentProduct](A211384AdjacentProduct.lean) gives
U−V>m(a(q)−a(p)) whenever mpq<n. At a least bad index this gives
**U−V≥k−l whenever pq<n**. The proof uses the extra increase in
a block of six steps between even indices after 25. Each pair gains
a multiple of three and a pair centered at a multiple of three gains
at least six.

[AdjacentRound](A211384AdjacentRound.lean) gives U−V≥k−l at any bad
index if ∑ j(j−2)<p over l<j<k. Rounding to successive common multiples
gives one unit of difference per step. [AdjacentLarge](A211384AdjacentLarge.lean)
proves that any of (k−1)³<3p+l³, k⁴≤3n or (k−l−1)(k−1)²<p suffices.
These estimates leave part of the range pq>n open.

[GlobalTriple](A211384GlobalTriple.lean) proves 4a(x)≤a(3x) for every
positive x. Using [GlobalLink](A211384GlobalLink.lean) and
[GlobalFull](A211384GlobalFull.lean), at **any** bad index in the forward
orientation with d=k−l one gets d^82<9^82(U−V)^65. In particular
U−V>4^r if d≥3^(r+1), and U−V>d if d≥729. No primality is required.

At a tight n as defined below, [GlobalPlateau](A211384GlobalPlateau.lean)
gives a(ri)=a(r)a(i) throughout (p−1)y≤i≤py whenever rpy divides n,
r<p and p is prime. If r is prime and there is a prime i strictly inside
this interval with r−1 dividing i−1, then ri is a smaller bad index.

[GlobalTwenty](A211384GlobalTwenty.lean) proves 66a(x)≤a(20x) for
every positive x. [GlobalAmplify](A211384GlobalAmplify.lean) improves
the forward inequality to d^186<6^186(U−V)^133 and gives **U−V>d
for d≥180**. More generally any inequality C a(x)≤a(sx) valid for
every positive x with s≥1 gives U−V>C for d≥3s.

[GlobalFifty](A211384GlobalFifty.lean) sharpens the effective forward
bounds to d^186<5^186(U−V)^133 and **U−V>d for d≥50** by choosing a
denser set of multiples between p and q.

[ScaleStride](A211384ScaleStride.lean) gives a descent criterion in
either orientation of kp and lq at a bad index, with 2≤l<k≤p<q,
p an odd prime, and q composite with q≥26. Put U=Qₖ(p), V=Qₗ(q)
and write R=M(k(p−1))/a(p−1), S=M(l(q−1))/a(q−1).
If the largest multiple of R below U is at most Qₖ₋₁(p), the largest
multiple of S below U is at most V and U+1 < 2V+a(⌊(k−l−1)/2⌋),
then q is a smaller bad index.

For n−1=kp, n=lq, p≥2, q>p, U=a(n−1)/a(p), V=a(n)/a(q),
[GlobalReverse](A211384GlobalReverse.lean) gives the same two bounds
when k≥2. Thus the cutoff 50 works in both orientations.

In the forward orientation with 3≤p<q<n, p prime and q composite
with q≥26, [ScalePeriod](A211384ScalePeriod.lean) gives an independent
test. Take H>0 dividing both U a(p−1) and V a(q−1). If H divides U−V−1
and M(q)≤H/gcd(H,V) then **q is bad**. Indeed H/gcd(H,V) divides the
increment at q minus one. With 2≤l, l+2≤k≤p and both preceding
stride tests, U≤2V+H suffices without the period condition.

[GlobalShort](A211384GlobalShort.lean) and [GlobalSix](A211384GlobalSix.lean)
lower the threshold in both orientations to **d≥41 for p≥2**. They use
the certified initial range to fit a finer set of multiples in [p,q].
For two odd primes p<q, [GlobalPrimes](A211384GlobalPrimes.lean)
compares U−V with ±1 modulo gcd(a(p−1),a(q−1)). Combining this
with the congruence on k−l proves **U−V≥k−l for every difference**
if gcd(p−1,q−1)>4.

The sharper bounds in [GlobalBounds](A211384GlobalBounds.lean)
give **U−V>d whenever d≥31** in either orientation with 2≤p<q,
using 35a(x)≤a(15x) and 40a(x)≤a(18x) for positive x.
For odd primes p<q, [GlobalTight](A211384GlobalTight.lean)
and [GlobalDeficit](A211384GlobalDeficit.lean) restrict any failure
of U−V≥d to explicit lists of 20 forward and 24 reverse triples
(G,d,U−V), where G=gcd(a(p−1),a(q−1)). In these lists d≤29,
the deficit is at most five, and G belongs to {3,6,9,12,15,18,27}.
These are necessary conditions on the parameters. They leave the
prime indices themselves unbounded.

### Removing an odd prime factor by descent

Suppose n=kp is bad, p an odd prime and k≥26 composite. Write
U=a(n)/a(p), C=gcd(a(k),a(p)), G=a(k)−a(k−1). If k−1 divides p−1,
[ScaleFirst](A211384ScaleFirst.lean) proves **Bad k whenever U≤2a(k−1)**.
At a least bad index, [ScaleAmplification](A211384ScaleAmplification.lean)
and [ScalePowerOffset](A211384ScalePowerOffset.lean) force

    U=m a(k−1)+1,   m≥2,   a(k) | C(mG−1),   m C G ≥ a(k)+C.

If k is a power of an odd prime r this implies m C>a(r), with no
upper bound on the exponent.

For any common divisor d of k−1 and p−1,
[ScalePowerProduct](A211384ScalePowerProduct.lean) gives descent to k
if a(k)≤U and U+M(k)≤a(k)+a(d). For k=r^(j+1) with r prime,
d≥r^j and a(kp)=a(k)a(p) suffice.

For k a power of an odd prime r, k−1 dividing p−1 and
U≤a(r)a(k−1)+1, [ScaleOffsetJump](A211384ScaleOffsetJump.lean)
forces U>a(p) or a(kp)−a(k(p−1))≥U+a(p−1) at a least bad index.
If p>r(k−1), [ScaleSeparated](A211384ScaleSeparated.lean) excludes
the first case. In particular an upper bound of 2a(k−1)+a(p−1)
on the increase across the last k positions gives descent.

### Descent with an odd prime and an unrelated composite

Let \(p\ge3\) be prime and \(d\ge26\) composite. Put
\(K=a(d)\), \(G=K-a(d-1)\), \(X=a(p)\), \(Z=a(p-1)\),
\(U=Q_d(p)\), \(B=Q_d(p-1)\), \(L=K/\gcd(K,XZ)\).
If \(dp\) is bad, then \(K\mid U\), \(U\ge LZ+d\), or
\(a(dp)-a(d(p-1))\ge U+LZ\). In the first case \(UG<K(1+h)\)
gives descent to \(d\) for any common divisor \(h\) of \(a(d-1)\),
\(Z\) and \(a(dp-1)\). More generally, for \(C>0\) with \(K\mid CU\),
one has \(UG\le K\) or \(CUG\ge K(C+h)\).

When \(d<p\), \(UG\le K\) and \(2G^2\ge K\), the index \(d\)
is bad even without assuming that \(dp\) is bad. If instead \(G\ge2\)
and \(UG\le K\), consider the first \(i\le d\) with \(Q_i(p)<a(i)\).
At this first failure, the two deficits from \(a(i)\) are positive,
distinct, strictly smaller than the increment at \(i\), and their
product is divisible by \(a(i)\). In particular
\(a(i)\le(M(i)-2)(M(i)-1)\).
See `cancel_jump`, `offset_split`, `balance_descent` and `defect_source`.

In fact for every prime power \(q^j\mid K\) and \(d<p\) we have
\(q^j\le U\). If \(G\ge2\) and \(UG\le K\), the first failure
described above occurs **strictly before** \(d\) and every prime
power dividing \(a(i)\) is smaller than its increment.
If \(dp\) is least bad, \(d<p\), \(UG\le K\), and \(X=q^j\)
with \(q\) prime, then \(G=\gcd(K,X)\), \(UG=K\),
\(qhG\mid a(d-1)\) and \(qh\mid U-1\).
See [ScaleEarlier](A211384ScaleEarlier.lean),
[ScalePowerFloor](A211384ScalePowerFloor.lean) and
[ScalePartial](A211384ScalePartial.lean).

### Lower bounds from prime powers at earlier indices

Let \(0<t<x\), \(xy\le n\) and \(y\mid n\). For **any**
\(0<i\le y\) and prime power \(P\mid a(i)\), [ScaleAny](A211384ScaleAny.lean)
gives \(P\,a(x)\le(a(x)-a(t))a(n)\).
A single such \(P\) with \(P(a(y)-a(y-1))>a(y)\) forces
\(a(x)a(y)<(a(x)-a(t))(a(y)-a(z))a(n)\) for every \(z<y\).

[ScaleLucas](A211384ScaleLucas.lean) and
[ScaleWitnesses](A211384ScaleWitnesses.lean) certify 14 prime terms.
[ScaleScan](A211384ScaleScan.lean) and [ScaleEvery](A211384ScaleEvery.lean)
use them to prove the strict inequality for every composite
\(26\le y\le30000\) with no bound on \(x\) or \(n\).
In particular, in the notation of the odd prime test above, for
\(26\le d\le30000\) and any prime \(p>d\), the strict inequality
\(CUG<K(C+h)\) forces descent when \(dp\) is bad, \(d\) is
composite, \(C>0\) and \(K\mid CU\).

### A large increment strictly before both indices

Write \(P=(a(x)-a(t))(a(y)-a(z))>1\) with \(0<t<x\) and
\(0<z<y\). Assume \(xy\le n\) and \(Pa(n)\le a(x)a(y)\).
[ScaleRapid](A211384ScaleRapid.lean) produces an index \(i<\min(x,y)\)
with \(G_i=a(i)-a(i-1)>2P\). When \(t=x-1\) and \(z=y-1\),
it also gives \(a(i)\le(G_i-2P)(G_i-P)\) and bounds every prime
power dividing \(a(i)\) by \(G_i-P\). This needs neither a unit
step nor any divisibility of \(n\). The earlier index has a large
increment. Establishing a smaller unit step would require more.

### A product test without any index divisibility

[ScaleLongEvery](A211384ScaleLongEvery.lean) and
[ScaleFree](A211384ScaleFree.lean) extend the earlier witness test
to **\(26\le y\le150000\)**, \(0<t<x,\ z<y,\ xy\le n\).
If \(a(y)-a(z)>1\), then
\[
a(x)a(y)<(a(x)-a(t))(a(y)-a(z))a(n).
\]
Apply the certificate at \(xy\) and use monotonicity to pass to
\(n\). No divisibility by either \(x\) or \(y\) is required.

In particular, take \(y\) composite in this range and let \(n\) be bad.
If \(a(n)=H\mathrm{lcm}(a(x),a(y))\) and \(b\) divides \(a(t),a(z)\)
and \(a(n-1)\), then the strict inequality
\((a(x)-a(t))(a(y)-a(z))H<\gcd(a(x),a(y))+b\)
forces \(z=y-1\) and descent to \(y\).
As the conjecture is certified in this range, this strict inequality
is impossible.

### Two smaller composite indices without alignment

Let \(J(i)=a(i)-a(i-1)\), \(P=J(x)J(y)\), \(x\ge2\),
\(y\ge26\) composite and \(xy\le n\).
If \(Pa(n)\le a(x)a(y)\), [drop_or_descent](A211384ScaleDilationDescent.lean)
gives descent to \(y\) or a pair of smaller composite indices
\(u<x,v<y\) with all of the following properties.

* \(P>1\), \(Pa(uv)<a(u)a(v)\), and \(J(u),J(v)>P\).
  The pair minimizes the sum of indices in its rectangle at this fixed
  threshold.
* \(Q_v(u)<Q_v(i)\) for every \(0<i<u\), and likewise with the
  roles reversed.
* For **every** \(u=md\) with \(m\ge2\), \(Q_m(dv)<Q_m(d)\)
  and \(\gcd(Q_m(d),Q_v(d))>1\). The same holds for \(v\).
* Both greedy multipliers \(a(u)/M(u)\), \(a(v)/M(v)\) are
  smaller than \(C=\gcd(a(u),a(v))\), and \(a(u)\le(J(u)-P)C\)
  with the symmetric bound for \(v\).

The theorem `corner_drop` gives the same conclusion under the strict
inequality of the preceding product test at any \(y\ge26\) composite.
A smaller pair of indices need not supply a smaller bad index.

To test the alternative with the two smaller composites, the terms
through \(\lfloor uv/2\rfloor\) suffice for several exclusions.
For every \(u=md\), \(v=ke\) with \(m,k\ge2\), one must have

\[
Q_m(d)>m,\qquad \gcd(Q_m(d),Q_v(d))>1,\qquad
\mathrm{lcm}(Q_m(de),Q_k(de))<Q_m(d)Q_k(e).
\]

The first two also hold with the indices exchanged. If for each
candidate \(u,v\) with both increments greater than \(P\) one of
these conditions fails for some factorization,
[half_descent](A211384ScaleHalf.lean) proves descent to \(y\)
under the same strict inequality. These tests do not require
computing \(a(uv)\).

### Reduction to two prime factors below the candidate

With \(P=J(x)J(y)>1,\ x,y\ge2,\ xy\le n\),
[ScalePrimeReduction](A211384ScalePrimeReduction.lean) proves that
\(Pa(n)\le a(x)a(y)\) implies the existence of primes \(p,q\)
and \(d\ge2\) with \(pqd<n\) and
\[
a(pqd)a(d)<a(pd)a(qd).
\]
When \(p=q=2\), the witness \(d\) must be a power of two.
The lower bound on \(d\) is essential, since \(a(4)<a(2)^2\).
The theorem `strong_drop_descent` in
[ScaleStrongDrop](A211384ScaleStrongDrop.lean) gives descent under
the earlier strict product test if all these triples are excluded.
The general inequality for the triples is open here.

### Uniform growth of quotient differences

Let 0<p≤q, d=k−l and a(lq)≤a(kp)+1. For any fixed A and r, and all
sufficiently large d, one has Qₖ(p)−Qₗ(q)>A dʳ uniformly in p,q,k,l.
This applies to both orientations of the two divisors at a bad index.
[ScaleGlobal](A211384ScaleGlobal.lean) gives growth across arbitrary
intervals. [ScaleReciprocal](A211384ScaleReciprocal.lean) treats the
case where the two products are close, and
[ScaleGlobalGap](A211384ScaleGlobalGap.lean) combines these bounds.

For L=⌊log₂d⌋, [ScaleDilate](A211384ScaleDilate.lean) and
[ScaleQuantified](A211384ScaleQuantified.lean) strengthen this to
L^L < (Qₖ(p)−Qₗ(q))^2359296 for all sufficiently large d.
They use the coloring bound after repeated dilation.

[ScaleTwin](A211384ScaleTwin.lean) gives a separate descent test.
If x<y≤2x and Q₂(x)=Q₂(y)=2, let s<t be primes in (x,y), s≥3.
Then Q₂(t−1)=Q₂(t)=3. If t≥14 and 2t−1 is composite, one of 2t−1
and 2t is bad and strictly below 2y.

### Composite bases

[GreedyWindowCheck](A211384GreedyWindowCheck.lean) tests pairs i,j
with i∣dʰ, j∣dᵉ−1 and gcd(a(i),a(j))>1. No bad n can have both
dʰ∣n and dᵉ−1∣n−1. This excludes n=dᵏ if k≥h and e∣k.
[GreedyClues](A211384GreedyClues.lean) and
[GreedyCompositeScan](A211384GreedyCompositeScan.lean) check every
composite d through 10000. Most use i=d and j=d−1. For odd d the
three tests are (h,e)=(2,2),(3,3),(5,1), skipping the last at 59².
For even d they use (4,4) or (4,2), using the finite base case as
needed at k=2. [GreedyCompositePower](A211384GreedyCompositePower.lean)
also states the consequences for arbitrary n in `composite_clue`.

### Large prime factors at a counterexample

A b-smooth integer has every prime factor at most b. At **any**
counterexample n, one of n and n−1 has a prime divisor **greater than 53**.
If n is odd, n itself has a prime divisor **greater than 47**. If n is
odd and 53-smooth, the only family left here is **n=11·53^(4k+6)**
for k≥0. In this family a(n) is even, so n−1 has a prime divisor
greater than 131. These conclusions put no bound on the number of prime
factors or their multiplicities.

[GreedySmooth](A211384GreedySmooth.lean) verifies a finite list of
integers is closed under multiplication by each allowed prime, except
when the product is divisible by a forbidden divisor. Each forbidden
divisor has a term with a specified common factor. The recurrence checks
in [GreedySmoothTables](A211384GreedySmoothTables.lean) give the
following [bounds](A211384GreedySmoothBounds.lean) for positive m.

| Hypotheses | Upper bound on m |
| --- | --- |
| m is 41-smooth, 3 mod 4 and 3∤a(m) | 4890467 |
| m is odd and 53-smooth, gcd(a(m),6)=1 | 3010867 |
| m is odd and 131-smooth, a(2m) is odd | 324761 |

At a bad n, the terms at the odd and even indices are coprime and the
even index has term divisible by three. If that term is even as well,
the odd index cannot be 53-smooth. Otherwise the even index is twice
an odd integer and cannot be 131-smooth. See
[GreedyOddMember](A211384GreedyOddMember.lean), `opposite` and `large_pair`.

At an odd bad 53-smooth index, n is 3 mod 4. Start with a prime
divisor that is 3 mod 4. [GreedyOddTables](A211384GreedyOddTables.lean)
checks the transitions on 271 products. There are two cases where
further multiplication is possible but only by a single prime.
[GreedySmoothTower](A211384GreedySmoothTower.lean) extracts the
corresponding powers. The family 43·29^(k+4) always has 7∣n−1 and
36163∣n, impossible since 13 divides both terms. The other family
11·53^(k+4) needs k≡2 mod 4 by tests at 3 and 5.
[GreedyTowerResidues](A211384GreedyTowerResidues.lean) and
[GreedyOddShapes](A211384GreedyOddShapes.lean), `smooth53_shape`, also
eliminate the isolated case n=51184739 using 799∣n and 11∣n−1.

### A prime divisor above 71 at every bad step

For every bad \(n\), [GlobalPair](A211384GlobalPair.lean) proves
that \(n\) or \(n-1\) has a prime divisor greater than 71.
An odd 71-smooth \(o\ge5000000\) with \(\gcd(a(o),6)=1\) must
equal \(59^k\) with \(k\ge4\) by [GlobalOddSupport](A211384GlobalOddSupport.lean).
Each of \(59^k-1\) and \(59^k+1\) has a prime divisor above 71 by
[GlobalNeighbour](A211384GlobalNeighbour.lean). If the even index
has an odd term, its earlier bound of 131 suffices.

If \(n\equiv3,4\bmod6\), [GlobalSharper](A211384GlobalSharper.lean)
gives a prime above 97 in the odd index and a prime above 163 in
the even one. When 15 or 45 divides the odd index, its bound rises
to 151 or 349 respectively.

### Excluding two 113-smooth neighbours

[GlobalPair113](A211384GlobalPair113.lean) raises the unconditional bound
to **113**. If both consecutive indices were 113-smooth, the even
index would have an even term and the odd index would have a term
coprime to six. The finite divisor checks and
[GlobalOddReduce](A211384GlobalOddReduce.lean) leave powers of
59, 73 and 109, or one of \(101\cdot59^k\), \(17\cdot73^k\),
\(41\cdot73^k\) and \(113\cdot109^k\).
[GlobalNeighbour113](A211384GlobalNeighbour113.lean) excludes the
pure powers using restrictions on the exponent of a smooth neighbour.
[GlobalMixed113](A211384GlobalMixed113.lean) handles the remaining
families using the terms at divisors of the even index.

### A prime divisor above 137

[GlobalPair137](A211384GlobalPair137.lean) proves that at any bad
\(n\), **at least one of \(n,n-1\) has a prime factor above 137**.
Suppose both indices are 137-smooth. Write \(o,e\) for the odd and
even indices. If \(a(e)\) is odd, the earlier smoothness test for
even indices rules it out. Otherwise \(a(o)\) is coprime to six.
The finite divisor constraints exclude \(137\mid o\) and
[GlobalShape137](A211384GlobalShape137.lean) leaves \(o=c\,p^k\),
\(k\ge3\), with the following possible cofactors.

| \(p\) | \(c\) |
| --- | --- |
| 59 | 1, 101 |
| 73 | 1, 17, 41 |
| 109 | 1, 113 |
| 127 | 1, 7, 17, 67, 97, 103, 721, 1751 |

For pure powers, smoothness of a neighbour constrains the exponent
through Euler's theorem. For the mixed cases one of 35, 91 or 1547
divides \(a(o)\). The surviving choices for the even index admit
finite sets of residues, including when two of their prime exponents
are unbounded. [GlobalFamilies137](A211384GlobalFamilies137.lean)
uses the residue tables to exclude consecutive indices.

### Executable test beyond the certified range

A separate Lean 4.33.1 `#eval A211384StreamTest.check` returned `true`.
The run found no further composite unit step through **8000000** and
gave **6∣a(53⁴)** at index 7890481. This is computational evidence.
The unconditional kernel proof above still ends at 5000000.

[GreedyStreamMod](A211384GreedyStreamMod.lean) checks prime cofactors
up to eight million. The array loop in
[GreedyStreamRun](A211384GreedyStreamRun.lean) returns no result on
a failed hint or a composite unit step after index 25.
[GreedyStreamCheck](A211384GreedyStreamCheck.lean) proves that a true
test result entails both conclusions for *any* hint function.
[GreedyStreamLink](A211384GreedyStreamLink.lean), `check_yields`,
carries the implication over to all odd 53-smooth indices since
53⁴ divides the entire exceptional family and 3 divides a(n−1) at
every odd n. The test result remains an explicit hypothesis in Lean.

### Descent through a factorization

Factor a bad n into an ordered list of integers d. For each occurrence
choose 0<e<d dividing n−1. Let x be the product of the factors after d.
[GreedyMixedStep](A211384GreedyMixedStep.lean) proves that the offset
a(dx)/a(x)−a(e) is at least d−e. Let S be the product of the offsets.
For every common divisor b of a(n−1) and all the a(e),
[GreedyMixedChain](A211384GreedyMixedChain.lean) gives S≡1 modulo b.

If S≤b then all offsets are one and each e=d−1. For every sublist in
any order, the term at its product equals the product of its terms.
[GreedyMixedPerm](A211384GreedyMixedPerm.lean) proves this by reordering
the lower bound. [GreedyMixedDescent](A211384GreedyMixedDescent.lean)
gives descent to a proper composite factor d≥26, or to a proper
two-prime subproduct qp≥26 for odd primes q<p with q−1 dividing p−1.
[GreedyMixedSquare](A211384GreedyMixedSquare.lean) treats a repeated
prime p with p²<n. Equality a(p²)=a(p)² forces a unit step at p².

For the prime factorization with e=p−1 this leaves an odd squarefree
index or an exact prime square at a least bad n, by
[GreedyMixedPrimes](A211384GreedyMixedPrimes.lean). Here every p−1
must divide n−1. Write `Tight n` for a bad n with these divisibilities
and equality a(n)=∏(a(p−1)+1), counting multiplicities.
[GreedyMixedSplit](A211384GreedyMixedSplit.lean) gives a(uv)=a(u)a(v)
for every uv dividing n in this case.

In fact for a tight n=pqx, p and q prime, 1<x<p, **qx is bad**.
By [GreedyMixedJump](A211384GreedyMixedJump.lean) the jump at qx
is one modulo a(p−1), and is strictly below a(x) since
a((q−1)x)=a(q−1)a(x). [GreedyMixedTriple](A211384GreedyMixedTriple.lean)
also gives descent for every tight product of three primes, choosing
p≥x and treating p=x separately. These tests do not yet bound S in general.

[GreedyTightLarge](A211384GreedyTightLarge.lean) also forces a prime
factor exceeding 53 in every tight counterexample, without using the
executable check. Otherwise the prime exceeding 47 must be 53, so
52 divides n−1 and the stronger bound for 4 dividing n−1 applies.

[ScaleGap](A211384ScaleGap.lean) proves a separation bound. For all
sufficiently large r and all 0<s≤b, if a(rs)≤a(r)² and
a(rs)−a(rs−b)≤a(r), then s^401<r^400. This applies to **every**
prime p and integer b with pb dividing a sufficiently large tight n.
Here r=max(p,b) and s=min(p,b), by [ScaleTight](A211384ScaleTight.lean)
and [ScaleRough](A211384ScaleRough.lean). In particular n is squarefree,
each p satisfies p^801<n^400, and the least prime factor tends to
infinity along any unbounded family. [ScaleCount](A211384ScaleCount.lean)
bounds the number of factors by 278(⌊log₂⌊log₂ n⌋⌋+1).

[ScaleOpposite](A211384ScaleOpposite.lean) applies the same estimate to
a unit step at n=kp, n−1=(k−1)q for primes p,q with k≥2.
If a(n)/a(p)=a(n−1)/a(q)+1 and p is sufficiently large, then
k^401<p^400 and p<(q−p)^401. These results use the Lean 4.34.1
[bridge](bridge434/README.md).

### Descent to an aligned prime square

For k,d≥2 put R(k,d)=(a(kd)−a((k−1)d))/a(d). At a bad kd, the
product of R(k,d) and the jump at d is one modulo every common divisor
of a(kd−1), a((k−1)d) and a(d−1). See
[GreedyStride](A211384GreedyStride.lean). When d=qx≥26 with q,x>1,
[GreedyRisePair](A211384GreedyRisePair.lean) gives descent to d if
(R(q,x)a(x)−x+1)R(k,d) does not exceed such a common divisor.

Take n=kp² bad, k≥2, p≥41 prime, with p²−1 dividing n−1. Write
X=a(p), Y=X−1, A=a(p²), B=a(p²−1), g=A−B and w=R(k,p²).
If p² is not bad then 1<g<Y, B=Y(Xl+g) for some positive l and
gw≡1 modulo B. [GreedyRiseRoot](A211384GreedyRiseRoot.lean) and
[GreedyRiseSquare](A211384GreedyRiseSquare.lean) give
w=Y+Xl+e with e>Y−g and e²≥Y. This uses the size of the increase
from (k−1)p², allowing a(p²)>X².

[GreedyRiseBound](A211384GreedyRiseBound.lean), `square_or_large`,
strengthens the conclusion. Either **p² is bad**, or
**(w−Y−X)²+1≥37X**, or the following conditions hold simultaneously.

* Y=e² with 18 dividing e.
* g+e=X, A=X(2Y+1−e) and B=Y(2X−e).

Indeed if the increase is small then l=1 and there is a positive
integer j<37 with e²+e+1=j(X+e). The divisibilities 3∣Y and 27∣B
leave only j=1. See [GreedyRiseSmall](A211384GreedyRiseSmall.lean),
[GreedyRiseFilter](A211384GreedyRiseFilter.lean),
[GreedyRiseRigidity](A211384GreedyRiseRigidity.lean) and
[GreedyRiseException](A211384GreedyRiseException.lean).

In this exception set P=a(p+1), D=P−Y, G=gcd(P,Y). Then P divides
D(2D+e−2) and the quotient is at least two by
[GreedyRiseNeighbor](A211384GreedyRiseNeighbor.lean). This forces
1521Y<2500D² and 39P<128GD. Thus for z²+1<37X and
cost((k−1)p²,p²−1)+1<(Y+X+z+1)A,
[GreedyRiseWidth](A211384GreedyRiseWidth.lean), `width_descent`,
proves descent to p² whenever 324 does not divide Y or either strict
inequality fails with D replaced by M(p+1)+1.

In the same exception [GreedyRisePrevious](A211384GreedyRisePrevious.lean)
forces a(p(p−1))=XY and a((p−1)²)≤Y². Equality in the latter requires
a(2(p−1))/Y to divide four, since it divides both Y=e² and 2X−e.
The theorem `previous_test` gives descent if this condition fails
and a((p−1)²)≥Y², or if a((p−1)²)>Y², under the same cost bound.

For a least bad n=p^(2(m+1)) with m≥1,
[GreedyRiseTail](A211384GreedyRiseTail.lean) gives
a(n)≥A(B+t)^m for positive t with t^m≤Y+X+z and z²≤Y.
Outside the same exception, `even_strong` allows z²+1≤37X instead.
This argument uses the product of the m offsets above p² in place
of the single increase w. The large-increase cases remain open.

### A threshold for every aligned composite factor

Suppose kd is the least bad index, k≥2, d≥26 composite and d−1 divides
kd−1. Write G=a(d)−a(d−1), a(d)=r M(d) and
w=(a(kd)−a((k−1)d))/a(d). [GreedyRiseThreshold](A211384GreedyRiseThreshold.lean)
gives **w≥r**. Indeed wG=1+z a(d−1) for an integer z≥1, while G≤M(d).
Thus w M(d)<a(d) suffices for descent regardless of the factorization of d.

When w≤2r−2, [GreedyRiseBand](A211384GreedyRiseBand.lean) forces z=1.
Hence wG=a(d−1)+1, (w+1)G=a(d)+1 and w+1 divides (w−r+1)M(d)−1.
[GreedyRiseMargin](A211384GreedyRiseMargin.lean) gives the extra bound

    r+1 ≤ (w−r+1)(M(d)−1).

If the doubling quotient falls to two at d, then d must be even.
In the case a(d)=2M(d), w≥3 because 3 divides M(d) and w=2 would
force 3 to divide a(d)+1.

[GreedyRiseDouble](A211384GreedyRiseDouble.lean) gives a stronger
test. At any bad kd with k≥2, d≥26 and d−1 dividing kd−1, assume
a(2d)=2a(d), w≤2 and a(d)≤2a(d−1). Then **there is a smaller bad
index**. Indeed 3 divides a(d) and cannot divide a(d−1), so d is even
and Q₂(d−1)≥3. Without an earlier bad index, the rise from 2(d−1)
to 2d is congruent to 2 or 1 modulo a(d−1). It is divisible by 3,
so it must exceed a(d−1), forcing a(d)>2a(d−1).

[GreedyRiseEdge](A211384GreedyRiseEdge.lean) extends the test to
2a(d)≤5a(d−1) with one possible configuration left. For composite
d≥26 at a least bad kd with d−1 dividing kd−1, Q₂(d)=2 and w≤2,
this bound requires **w=1**, a(d)=M(d)=2a(d−1)+1, Q₂(d−1)=3 and
a(d−1)≡1 modulo 3. Whether such a configuration can occur remains open.

### A necessary split at the half index

Suppose \(d=2m\), \(m\ge13\), and \(a(d)=2a(d-1)+1\).
Write \(T=Q_2(m)\), with \(Q_k(i)=a(ki)/a(i)\).
Then \(m\) is coprime to six and \(T\) is odd. Comparing the
last two steps with those at \(m\) gives two possibilities.

* If \(T>2Q_2(m-1)\), then \(2M(2m-1)\ge a(m)\).
* If \(T<2Q_2(m-1)\), then \(T M(m)>a(m-1)+1\).

If also \(a(d)=M(d)\) and \(m\) is a prime power, only the first
case is possible and \(T\ge5\). This excludes simultaneous prime
powers \(m\) and \(2m-1\) for \(m\ge14\).
With \(Q_2(d)=2\), writing \(C\) for the carry at scale two,
\(R=a(m)/M(m)\), and \(g=\gcd(C,R)\), the quotient \(T\) equals
\(C/g\). The carry at scale four is \(2JC\) for a divisor \(J\)
of \(R/g\) coprime to \(T\). See `half_margin`, `power_pair`, `edge_carry` and `power_step`.

### When the predecessor is prime

In the remaining doubled configuration \(d=2m\) with \(m\ge13\),
suppose \(2m-1\) is prime, \(Q_2(2m-1)=3\) and \(Q_2(2m)=2\).
Then \(m\equiv1\bmod 6\), \(9\mid a(2m-2)\), and
\(a(2m)\equiv3\bmod18\). For each \(s\mid m\), \(a(2s)\)
is odd and \(9\nmid a(4s)\).
[EdgePairCheck](A211384EdgePairCheck.lean) checks the resulting
restrictions on individual prime divisors and pairs. Under the hypotheses
of `double_edge`, if \(d-1\) is prime, \(m\) must have a prime
factor above 772. Thus when all factors of \(m\) are at most 772,
[smooth_descent](A211384EdgeDescent.lean) proves there is a smaller
bad index.

### Growth constraints at every factorization

Put \(P=\mathrm{lcm}_{s\mid m,\ s<m} a(2s)\) and suppose
\(m\ge13\) and \(a(2m)=M(2m)=2a(2m-1)+1\).
[EdgeGlobal](A211384EdgeGlobal.lean) proves that at least one of
the following holds, with \(p\ge2\) in both clauses.

* For every \(m=ps\), \(P=b\,a(2s)\) with \(b>Q_2(2s)\),
  \(p^{186}<4^{186}b^{133}\), and \(3p<2b\) for \(p\ge121\).
* For every \(2m-1=ps\), \(M(2m-1)=b\,a(s)\) with
  \(p^{186}<4^{186}(2b)^{133}\), and \(3p<4b\) for \(p\ge121\).

Under the additional conditions of the prime predecessor case above
and \(m\ge14\), [EdgeLinear](A211384EdgeLinear.lean) gives a prime
\(p>772\) with \(m=ps\), \(s\ge61\), \(P=b\,a(2s)\),
\(\gcd(b,6)=1\) and \(b>(3\lfloor p/4\rfloor+2)Q_2(2s)\).

### Restrictions on the adjacent terms

Under the hypotheses of `double_edge` and a prime predecessor,
[EdgeFollow](A211384EdgeFollow.lean) proves \(Q_2(d-2)=3\),
\(2d-3\) prime, and \(2a(2d-3)+7=3a(d)\).
For every \(p\mid m\) and \(q\mid m-1\), the two numbers \(a(4p)\)
and \(a(4q)\) have gcd exactly six by
[EdgeCongruence](A211384EdgeCongruence.lean).
If \(m=pq\) with both factors prime, [EdgeSemi](A211384EdgeSemi.lean)
makes the earlier cofactor bound explicit with
\(b=a(2p)/\gcd(a(2p),a(2q))\).

Even without a prime predecessor, if \(Q_2(m)=3\) then
[EdgeTriple](A211384EdgeTriple.lean) forces \(2t-1\) prime
for **every** prime \(t\) in \((m,2m)\), assuming
\(a(2m)=2a(2m-1)+1\), \(Q_2(2m-1)=3\), \(m\ge13\)
and no bad index through \(4m-2\).

### The half-index quotient is at least seven

Suppose \(m\ge13\), \(a(2m)=2a(2m-1)+1\),
\(Q_2(2m-1)=3\), and no index through \(4m-2\) is bad.
Let \(T=Q_2(m)\) and \(V=Q_3(m)\).
[EdgeSeven](A211384EdgeSeven.lean) gives
**\(T\ge7\), \(V\ge8\), \(T<V<3T/2\), \(4\mid V\)**.
In particular \(T=7\) forces \(V=8\). There is no multiple
of four in the interval for \(T=5\), since \(a(m)\) is odd and
\(4\mid a(3m)\).

For \(T=3\), the certified exclusion through five million lets us
use [EdgeBertrand](A211384EdgeBertrand.lean) to find a prime \(t\)
with \(m\le t\) and \(3t<4m-2\). At any prime \(t\ge14\)
with no bad index through \(3t\), the increments at \(3t-2\),
\(3t-1\), \(3t\) sum to at least five. Since \(Q_3(t-1)\ge4\),
this forces \(Q_3(t)\ge5\) by integrality, contradicting
\(a(3t)<3a(2m-1)<9a(m)/2\).
See [EdgeTripleBound](A211384EdgeTripleBound.lean).
[EdgeThreePrimes](A211384EdgeThreePrimes.lean) also gives at least
201 primes in \((m,4m/3)\) for \(m\ge2250000\).

### Local consequences of a half-index quotient of seven

Continue with \(T=7\). For each prime \(t\) satisfying \(m<t\)
and \(3t\le4m-2\), [EdgeShortPrime](A211384EdgeShortPrime.lean)
gives \(Q_2(t)=6\) and \(7a(m)<6a(t)<8a(m)\).
If there are two earlier primes between \(m\) and \(t\), then
[EdgeStable](A211384EdgeStable.lean) gives
\[
 Q_2(t-1)=Q_2(t)=6,\qquad Q_3(t-1)=Q_3(t)=8.
\]
As \(3\mid a(3t-1)\), the latter identity forces
\(a(3t-1)-8a(t-1)\in\{3,6\}\). In particular \(4\nmid a(3t-1)\).
[EdgeAvoid](A211384EdgeAvoid.lean) excludes \(t\) in the classes
\(11\bmod16,\ 19\bmod28,\ 33\bmod49,\ 35\bmod52\).
At \(u=(3t-1)/2\), [EdgeRatio](A211384EdgeRatio.lean) gives
\(3\le Q_2(u)\le7\), with only 3 and 6 possible for prime \(u\).

### Excluding seven up to a 128-bit half index

[EdgeAP](A211384EdgeAP.lean) checks triples of primes \(r<s<t\)
with \(t\equiv11\bmod16\). A row starting at \(L\) certifies all
\(L\le m<r\) at once, since \(3t+2\le4L\). The next row starts at \(r\).
[EdgeTriplesLow](A211384EdgeTriplesLow.lean) and
[EdgeTriplesHigh](A211384EdgeTriplesHigh.lean) certify all 259 rows
with Lucas witnesses for the three primes in each row. The kernel checks
coverage from 2250000 through \(2^{128}\).

In the setting of the seven bound, [EdgeNine](A211384EdgeNine.lean)
therefore proves \(Q_2(m)\ge9\) and \(Q_3(m)\ge12\) for
\(m\le2^{128}\). If \(2m-1\) is prime, \(a(2m)\equiv3\bmod18\)
also excludes nine, giving \(Q_2(m)\ge11\). The theorem
`small_half_descent` applies these tests to an aligned small rise with
\(d\le 2^{129}\). The bound on \(m\) is specific to the prime coverage.
These tests leave larger quotients open.

### A constraint at 193 or more interior primes

Even without a size cutoff, in the case \(T=7\) the doubling quotient
is nonincreasing in a final interval by [EdgeTail](A211384EdgeTail.lean).
For \(U=(3t-1)/2\) with \(t\) an interior prime after the first two,
at most five such primes can have \(Q_2(U-1)\ne Q_2(U)\).
[EdgeTailPrime](A211384EdgeTailPrime.lean) and
[EdgeTailCount](A211384EdgeTailCount.lean) give at least 193 distinct
primes \(m<t,\ 3t\le4m-2\) satisfying one of the following.

* \(U\) is composite, \(Q_2(U)=3\), and \(a(U)-a(U-1)=2\).
  If \(U\) is even, \(a(t-1)\equiv6\bmod9\).
* \(U\) is prime, \(t\equiv1\bmod4\), and either \(Q_2(U)=6\)
  or both \(Q_2(U)=3\) and \(3t-2\) is prime.

### A later prime test and a forced lcm before a bad double

[EdgeTailChain](A211384EdgeTailChain.lean) gives a further test for
\(T=7\). Once \(Q_2(U)=3\) at an interior point with \(U\)
as above, each prime \(U<p<2m\) has \(2p-1\) prime
and \(p\equiv1\bmod3\).

Separately, suppose only that \(d\ge3\), \(2d\) is bad,
\(Q_2(d)=2\) and \(a(d)=2a(d-1)+1\). Then
[EdgeReset](A211384EdgeReset.lean) gives
\[
 d\equiv10\bmod12,\quad a(d-1)\equiv4\bmod12,\quad
 a(2d-1)=M(2d-1)=4a(d-1)+1.
\]
Indeed \(M(2d-1)>a(d-1)\), so the multiplier is less than four.
The term is coprime to six, forcing multiplier one.
Also \(d>5000000\), and \(d-1,d\) have prime factors above 97 and
163 respectively. These statements require no alignment or minimality.

### Counting increases without a minimality assumption

Assume \(m\ge13,\ a(2m)=2a(2m-1)+1\) and \(Q_2(2m-1)=3\).
[EdgeNineGap](A211384EdgeNineGap.lean) and
[EdgeFiveJump](A211384EdgeFiveJump.lean) show that among primes
\(m<t,\ 3t\le4m-2\) congruent to 11 modulo 16, two suffice to
exclude \(T=9\) and five suffice to exclude \(T\le13\).
Neither test requires a size bound on \(m\) or minimality.

A second method uses primes \(t\equiv257\bmod432\).
Then \(32\mid2(t-1)\) and \(27\mid2t-1\), so the increase
from \(a(2t-2)\) to \(a(2t-1)\) is at least 120, the gcd of
\(a(32)=360\) and \(a(27)=240\). If \(Q_2(t)\le120\), then
\(Q_2(t-1)<Q_2(t)\) since \(a(t)=a(t-1)+1\). Hence
\(a(2t)>a(2t-2)+a(t)\). [EdgeSpan](A211384EdgeSpan.lean)
sums the increases over disjoint intervals.

[EdgeRowsA](A211384EdgeRowsA.lean), [EdgeRowsB](A211384EdgeRowsB.lean)
and [EdgeRowsC](A211384EdgeRowsC.lean) certify 40 such primes in
\((m,2m)\) for every \(2500000\le m\le2^{128}\) via 116 rows
of Lucas certificates. Thus
\[
  a(4m-2)>120a(m)\quad\text{or}\quad a(4m-2)\ge a(2m)+40a(m).
\]
Substituting \(a(4m-2)=3a(2m-1)\) gives \(T\ge81\).
[EdgeEightyThree](A211384EdgeEightyThree.lean) excludes equality.
At the second selected prime \(s\), the doubling quotient is a
multiple of three. A value of at least 84 leaves insufficient room
for the remaining 38 increases. A value of at most 81 forces
\(81a(s)>83a(m)\), so those increases again exceed the available growth.
Hence **\(T\ge83\) and \(Q_3(m)\ge84\)** through \(m=2^{128}\).
[EdgeEighty](A211384EdgeEighty.lean) gives the aligned descent test
and the unaligned bad-double consequence. The use of 40 primes gives
a finite range for these numerical bounds.

### Arbitrary disjoint jumps and drops to two

[EdgeJumpSum](A211384EdgeJumpSum.lean) and
[EdgeMixedCost](A211384EdgeMixedCost.lean) allow different scales
on disjoint intervals. More generally, take \(k\ge2,\ s<t\)
and \(ks\le i<j\le kt\). If a common divisor of \(a(i),a(j)\)
exceeds \(Q_k(t)(a(t)-a(s))\), then \(Q_k(t)>Q_k(s)\) and
\(a(kt)>a(ks)+a(t)\). Equality in the divisor test suffices if
one endpoint is interior. See [EdgeJumpRange](A211384EdgeJumpRange.lean).
For increases at consecutive arguments with upper bounds \(B_i\)
on the new quotients, [EdgeJumpProduct](A211384EdgeJumpProduct.lean)
gives a factor of at least \(\prod B_i/(B_i-1)\).
[EdgeCostExamples](A211384EdgeCostExamples.lean) includes common
divisors 90720 and 65520 for specific double and triple progressions.

[EdgeInitial](A211384EdgeInitial.lean) checks \(Q_2(n)>2\) for
\(7\le n\le2500000\). For \(400\le n\le2^{129}\) and \(m=\lceil n/2\rceil\),
[EdgeHalfGrowth](A211384EdgeHalfGrowth.lean) proves
\[
  a(2n)>120a(m) \quad\text{or}\quad a(2n)>a(n)+40a(m).
\]
Thus \(Q_2(n)=2\) with \(7\le n\le2^{129}\) forces \(n>2500000\)
and \(a(n)>40a(m)\). In this range a drop to two cannot occur
at **any semiprime**, including twice a prime. No counterexample
or minimality hypothesis is required.

### A semiprime immediately before an exceptional bad double

[EdgeFourth](A211384EdgeFourth.lean) gives \(43a(n)\le a(4n)\) for
\(200\le n\le2^{128}\) by combining the half-index bound with
integrality. Iterating it shows that an exact reset \(a(pq)=M(pq)\)
at \(5000000<pq\le2^{128}\), with \(p,q\) prime and \(p\ge4\),
requires \(p\ge120\) by [EdgeSemiReset](A211384EdgeSemiReset.lean).

Now suppose \(2d\) is bad, \(d\ge3,\ Q_2(d)=2\) and
\(a(d)=2a(d-1)+1\). If \(2d-1=pq\) with \(p\le q\) prime,
then **\(6269\le p<q\)** with **no upper bound on \(d\)**.
In particular \(d\ge19653316\).
By [EdgeSemiGcd](A211384EdgeSemiGcd.lean), \(g=\gcd(a(p),a(q))\)
and \(Q_p(q)\) are both 5 modulo 6, and \(a(p)=gQ_p(q)\).
Indeed the exact lcm is 2 modulo 3, while each prime term is 1
modulo 3. [EdgeSemiTable](A211384EdgeSemiTable.lean) uses
26 prime terms \(a(i)\) at indices \(i\le p\). A selected term
bounds \(Q_p(q)\) below by \(a(i)+p-i\), forcing \(g<34\)
for each remaining \(p<6269\). No such divisor works.
[EdgeSemiClosed](A211384EdgeSemiClosed.lean) combines the exclusions.

### A larger interval of excluded jumps without alignment

Let \(n\ge4\) be even and bad, and assume \(6\mid a(n)\).
If \(5a(n-2)<4a(n-1)\), then \(a(n-1)=M(n-1)\).
Indeed the multiplier is below five and coprime to six. Thus \(n-1\)
cannot be a prime power, and if \(n-1=pq\) with primes \(p\le q\)
then \(6269\le p<q\), by [EdgeUniversalReset](A211384EdgeUniversalReset.lean).

For either a prime power \(n-1\) or a semiprime \(n-1\) with
smaller prime factor below 6269, [EdgeUnaligned](A211384EdgeUnaligned.lean)
therefore gives \(4a(n)\le5a(n-2)+4\).
For \(n=kd\), substitute the upper bound on \(a(n-2)\) starting
at \(k(d-1)\) and using only the next \(k-2\) moduli.
At \(k=2,\ Q_2(d)=2\) this gives
\(8a(d)\le5Q_2(d-1)a(d-1)+4\).
In particular **\(15a(d-1)+4<8a(d)\le16a(d-1)\) is impossible**,
and if \(3\nmid a(d-1)\) the upper limit improves to \(24a(d-1)\).
No alignment, exact jump identity, or minimality is assumed.

### Descent using remainders on two intervals

Suppose \(n\) is bad, \(i<n,\ 26\le j<n\) with \(j\) composite,
and \(j\le t\). Write \(S=a(n)-a(i), R=a(t)-a(j-1)\).
Take any \(X\) dividing \(S,R\) and \(Y\) dividing both
\(a(n-1)-a(i)\) and \(a(t)-a(j)\).
[GreedyDisjoint](A211384GreedyDisjoint.lean) proves that
\(R<2S\) and \(M(j)S<XY+R\) force \(j\) bad.
[GreedyReduced](A211384GreedyReduced.lean) also proves this if
\[
  v<2u,\qquad M(j)u<Y+v,\qquad
  u=(S/X)\bmod Y,\quad v=(R/X)\bmod Y .
\]
Indeed \(v\equiv (a(j)-a(j-1))u\pmod Y\).

For \(n=kd,\ i=(k-1)d,\ t=ld,\ j=(l-1)d+1\), with \(k,l,d\ge2\),
take \(X=a(d)\). The two quotients are the rises at \(k\) and \(l\).
[GreedyBlockResidue](A211384GreedyBlockResidue.lean) shows that
equal rises modulo \(Y\) and \(M(j)\le Y\) suffice by themselves
under the same index and divisibility conditions. This uses no bound
on the actual increases and no alignment of the predecessor indices.
The necessary common divisors need not exist at the required size.

### A single difference and an unbounded rise

Suppose \(n=kd\) is bad with \(k\ge2,\ d\ge26,\ Q_2(d)=2\).
Set \(X=a(d),\ Y=a(d-1),\ D=a(kd-1)-a((k-1)d)\),
and \(W=(a(kd)-a((k-1)d))/X\). Take \(w\in\{0,1,2\}\).

* Assume \(Y\mid D,\ W\equiv w\pmod Y\), and either \(2X\le5Y\)
  or \(Y\) even and \(X\le3Y\). Then \(w=1,\ X=M(d)=2Y+1\),
  \(Q_2(d-1)=3\), and \(d\) is even. [EdgeReduced](A211384EdgeReduced.lean)
  uses \(XW=D+1\) and the strict inequality \(3Y<2X\).
  If \(d-1\) is prime and \(Y\) is even,
  [EdgeResiduePrime](A211384EdgeResiduePrime.lean) gives a smaller bad index.
* We can weaken the congruences to \(Y\mid 2D,\ 2W\equiv2w\pmod Y\)
  with \(2X\le5Y\). [EdgeHalfResidue](A211384EdgeHalfResidue.lean)
  leaves only one additional possibility, \(w=2,\ 4X=7Y+2\),
  \(Y\equiv10\pmod{12},\ Q_2(d-1)=3,\ 2\mid d,\ 3\nmid d-1\).

For **every semiprime \(d\)** in the first case there is a smaller
bad index. Indeed \(d=2m\) with \(m\) prime. The exceptional identity
and \(Q_2(d-1)=3\) would force \(Q_2(m)\ge7\) by minimality,
whereas [ProngTwice](A211384ProngTwice.lean) gives \(Q_2(m)\in\{3,6\}\).
See [EdgeResidueDescent](A211384EdgeResidueDescent.lean) and
[EdgeResidueFull](A211384EdgeResidueFull.lean). The same conclusion
holds for the weaker congruences when the additional possibility is
excluded. Neither test requires \(d-1\mid kd-1\) or a bound on \(W\).

### The additional ratio at twice a prime

For \(d=2m,\ m\ge14\) prime, suppose the extra possibility
\(4a(d)=7a(d-1)+2,\ 3\nmid d-1,\ Q_2(d-1)=3,\ Q_2(d)=2\)
holds with no bad index through \(4m-2\). Then
[EdgeSevenFour](A211384EdgeSevenFour.lean) forces
\[
  Q_2(m)=6,\qquad Q_3(m)=8,\qquad Q_2(m-1)\le3,\qquad a(m)\equiv3\pmod7 .
\]
Here \(m\equiv1\pmod3\) forces \(8a(m)\le a(3m)\).
The upper bound \(a(3m)<3a(2m-1)\) excludes \(Q_2(m)=3\).
Since \(a(m)\) is odd, \(Q_3(m)\) must be a multiple of four.

### A drop at four times a prime forces descent

If \(m\ge200\) and no bad index is strictly below \(4m\), then
\(8a(m)<a(4m)\), with no upper bound on \(m\).
[TriEight](A211384TriEight.lean) uses three primes \(m<t<4m/3\).
If \(a(4m)\le8a(m)\), each has \(Q_2(t)=3,\ Q_2(t-1)=2\)
and \(5a(t)\le a(3t)\). The two intervening rises would then make
the last \(a(t)\) greater than \(9a(m)/4\).

In particular, at \(d=2m\ge8\), a fall of \(Q_2\) to two forces
\(Q_2(m)\ge5\) and \(M(d)>2a(m)\) if no bad index lies below \(2d\).
At \(d=4q\) for prime \(q\), the terms at the maximal proper divisors
all divide \(2a(2q)\). Thus **a fall at \(4q\) implies a bad index
strictly below \(8q\)** by [TriFour](A211384TriFour.lean).
This requires neither a residue bound nor alignment.

### A strict decrease at scale two or three

For every \(n\ge7\) with \(Q_2(n)=2\), there are \(p\in\{2,3\}\),
a prime \(q\) with \(p,q\) not both two, and \(z>1\) such that
\[
  pqz\le2n,\qquad Q_p(qz)<Q_p(z).
\]
This applies even inside an interval of quotient two. It requires no
unit step and no restriction on the number of prime factors of \(n\).

Under the negation of this conclusion, [TriSeed](A211384TriSeed.lean)
propagates \(Q_3(i)\ge12\) by induction for \(7\le i,\ 3i\le2n\).
[TriDrop](A211384TriDrop.lean) uses a least index with doubling
quotient two. Removing an odd prime factor must leave at most six,
and the only remaining case is twice a prime \(r\).
Here \(Q_2(r)\le6\) gives \(a(3r)<a(4r)\le12a(r)\), a contradiction.
A strict decrease of the displayed kind has not been excluded in general.

### Powers of two times a prime

Suppose \(m\ge4\) and \(Q_2\) falls from above two to two at \(2m\).
Let \(b>0\) be a common multiple of \(Q_2(m/p)\) for all odd primes
\(p\mid m\). [TriBudget](A211384TriBudget.lean) shows
\(M(2m)\mid b\,a(m)\), so \(Q_2(m)\mid2b\).
For \(m\le2^{128}\) this forces \(b>20\). When also \(b\le40\),
the only option is \(Q_2(m)=2b,\ a(2m)=2M(2m),\ Q_2(2m-1)=3\).

Consequently no such fall is possible at \(2^j q\le2^{129}\)
with \(q\) prime and \(1\le j\le7\).
[TriPowers](A211384TriPowers.lean) takes \(b=Q_2(2^{j-1})\le18\).
Without any size cutoff, at \(8q\) with no bad index below \(16q\)
one must have \(q>2^{126},\ Q_2(4q)=6,\ Q_2(8q-1)=3\),
\(M(8q)=3a(4q)\) and \(18\nmid a(4q)\).
These bounds use neither alignment nor a residue of the rise.

### The two primes can be required to differ

[TriNine](A211384TriNine.lean) and [TriCross](A211384TriCross.lean)
show that if \(n\ge7,\ Q_2(n)=2\) and there is no bad index below
\(2n\), a prime \(q\) and an integer \(z\) must satisfy one of

* \(q\ne2,\ z\ge7,\ qz\le n,\ Q_2(qz)=2<3\le Q_2(z)\),
* \(q\ne3,\ z\ge6,\ 2qz\le n,\ Q_3(qz)<9\le Q_3(z)\),
* \(q\ne3,\ z\ge7,\ 3\nmid z,\ 2qz\le n,\ Q_3(qz)<12\le Q_3(z)\).

In the absence of the last two alternatives, \(Q_3(t)\ge9\)
for \(6\le t\le n/2\), with a bound of twelve if \(3\nmid t\).
The prime induction step uses \(4\mid a(3i)\) at two consecutive
arguments with coprime terms. The three alternatives stay open.

### Counting distinct small prime divisors

If \(a(2m)\) is odd then at most five distinct prime factors
of \(m\) are at most 1118. If \(a(m)\) is coprime to six, at most
seven distinct prime factors of \(m\) are at most 966. These bounds
allow arbitrary additional large primes. [UniversalGraph](A211384UniversalGraph.lean)
checks sets of prime factors by rejecting incompatible pairs using the
terms at their products. The certificates are in
[UniversalEven](A211384UniversalEven.lean) and
[UniversalOdd](A211384UniversalOdd.lean).
At a bad index \(n\), one of \(n,n-1\) has at most seven distinct prime
factors up to 966, by [UniversalPair](A211384UniversalPair.lean).

### Large jumps with a smooth half index

Suppose \(m\ge4,\ 4m\) is bad, \(Q_2(2m)=2\), and \(a(2m)\) is odd.
Then \(a(2s)\) is odd and \(4\nmid a(4s)\) for every \(s\mid m\).
If \(5a(4m-2)<4a(4m-1)\), either a prime above 826 divides \(m\),
or \(m\ge2^{32}\) and one of \(167^3,317^3,431^3\) divides \(m\).

If \(3\nmid a(2m-1)\) and
\(15a(2m-1)+4<8a(2m)\le24a(2m-1)\), the latter alternative requires
\(m\ge2^{80}\) and one of \(167^4,317^4,431^4\) dividing \(m\).
This applies in particular to \(a(2m)=2a(2m-1)+1\).
[UniversalTree](A211384UniversalTree.lean) checks ordered prime
factorizations with repetitions. [UniversalCert](A211384UniversalCert.lean)
tests their predecessors, and [UniversalJump](A211384UniversalJump.lean)
applies the unaligned jump bound.

### Reassigning factors at the least product

Let \(P>1\) be the product of the jumps at \(x,y\ge2\), with
\(xy\le n\) and \(P a(xy)\le a(x)a(y)\).
There exist \(m,d,v\) with \(m\) an odd prime or four,
\(d\ge2,\ md\le v,\ mdv<n\), and
\[
  Q_m(v)<Q_m(d),\qquad Q_d(v)<Q_d(m).
\]
[DilationExchange](A211384DilationExchange.lean) minimizes \(uv\)
at the strict inequality \(P a(uv)<a(u)a(v)\), breaking ties by \(u\).
Moving any factor \(m>1\) from \(u\) to \(v\) proves the first inequality
for \(d=u/m\), and interchanging \(m,d\) proves the second.
[DilationSharp](A211384DilationSharp.lean) chooses \(m\) and proves
descent under the earlier product-of-increments test if no such
simultaneous decrease occurs. Only terms before \(n/2\) are needed
to test those two inequalities. [DilationSeparated](A211384DilationSeparated.lean)
also gives a prime scale \(p\) and \(b,c\) with \(pb\le c,\ pb^3\le c^2\)
and \(Q_p(c)<Q_p(b)\).

### A crossing on scale two alone

[TriOnly](A211384TriOnly.lean) proves an unconditional alternative.
If \(n\ge7\) and \(Q_2(n)=2\), some odd prime \(q\) and \(z\ge8\)
with \(qz\le n\) satisfy
\[
  Q_2(qz)<c\le Q_2(z),\qquad
  c=\begin{cases}4&z\text{ even},\\6&z\text{ odd}.\end{cases}
\]
Without such a crossing, induction gives those lower bounds at every
index from 8 to \(n\). An odd prime inherits the even bound and rounds
up to a multiple of three. At the first failure every odd prime deletion
leaves an index below eight. The greedy rule excludes the remaining
possibilities of a power of two, twice a prime, or four times a prime.

### Predecessors with three or more prime factors

Let \(n\ge4\) be bad, \(6\mid a(n)\), and \(5a(n-2)<4a(n-1)\).
Write \(n-1=pqz\) with primes \(p,q\) and \(z>0\) supported on
those primes. Then
\[
  \gcd(Q_p(z),Q_q(z))\, Q_p(qz)=Q_p(z).
\]
In particular either the quotient decreases or it stays equal and
the two earlier quotients are coprime. Both earlier quotients are
coprime to six. [TriReset](A211384TriReset.lean) divides the lcm of the
two maximal proper-divisor terms by \(a(z)\).
[TriPrevious](A211384TriPrevious.lean) excludes \(n-1=25q\le2^{128}\)
with \(q\) prime since \(Q_5(5)=31\) and \(Q_5(5q)>43\).

For **any even** \(n\) under the same jump and divisibility hypotheses,
if \(n-1\) is 126-smooth then \(n\equiv6\bmod12\).
[UniversalPrevious](A211384UniversalPrevious.lean) thus gives
\(4a(n)\le5a(n-2)+4\) for all other even classes with this
smoothness condition, including multiples of four.

### Two witnesses below half the smaller index

Under the normalized product hypothesis with \(x\ge y\), let \(i<y\)
be least with \(P Q_i(x)<a(i)\). For each \(z=x,x-1\) there is
a proper divisor \(d\ge2\) of \(i\) with
\[
  P Q_d(z)\ge a(d)+M(d),\qquad
  Q_{i/d}(dz)\big(a(d)+M(d)\big)<a(i).
\]
[DilationSurplus](A211384DilationSurplus.lean) uses a minimal failed
divisibility to gain a full modulus. [DilationTwin](A211384DilationTwin.lean)
produces distinct prime factors of the two greedy multipliers.
For the two divisors \(d,e\), [DilationHalf](A211384DilationHalf.lean)
gives \(2d,2e,\mathrm{lcm}(d,e)<y\) and
\(\gcd(a(d),a(x))\nmid P,\ \gcd(a(e),a(x-1))\nmid P\).

At a least bad \(yp\), for \(26\le y<p\), \(y\) composite,
\(p,q\) prime, \(a(p)=q^j\), and \(Q_y(p)J(y)\le a(y)\) with
\(J(y)=a(y)-a(y-1)\), [DilationSingle](A211384DilationSingle.lean)
proves \(qJ(y)\mid a(d)\) and \(q\mid a(d)/M(d)\) for some
\(2\le d<y/2\) dividing none of \(y,p-1,yp-1\).
This gives a descent test using \(a(\lfloor(y-1)/2\rfloor)<qJ(y)\).

### A predecessor of the form 25q beyond the effective range

Suppose \(4m\) is bad, \(m\ge13,\ Q_2(2m)=2\),
\(a(2m)=2a(2m-1)+1\), and \(4m-1=25q\) with \(q\) prime.
Put \(s=5q\) and \(S=a(s)\). With no size cutoff,
[TriFiveGrid](A211384TriFiveGrid.lean) proves
\[
   S\equiv47\bmod48,\quad a(5s)=31S=4a(2m-1)+1,\quad
   Q_2(s)\in\{3,6\},\quad Q_3(s)=16,\quad Q_4(s)=18 .
\]
Indeed \(Q_5(s)\) divides the prime \(Q_5(5)=31\).
The multiples \(2s,3s,4s\) lie on opposite sides of the jump at
\(2m\). Their terms are multiples of \(3S,4S,6S\) respectively.

If \(4m\) is the least bad index, [TriFiveHalf](A211384TriFiveHalf.lean)
then gives \(Q_2(m)\in\{7,11,15\}\) and \(Q_3(m)=Q_2(m)+1\).
This uses \(16S<a(3m)<18S\) and \(2a(2m)=31S+1\).

### Descent from the gcd of two predecessor terms

For \(26\le y\le x\), \(y\) composite and \(xy\le n\), put
\(P=J(x)J(y)\), where \(J(i)=a(i)-a(i-1)\).
[DilationCheckSweep](A211384DilationCheckSweep.lean) proves
\[
 P a(n)\le a(x)a(y),\qquad \gcd(a(x-1),a(y-1))\le P
 \quad\Longrightarrow\quad \mathrm{Bad}(y)\ \wedge\ \mathrm{Earlier}(n).
\]
There is no restriction on the number of prime factors of either index.
[DilationSweep](A211384DilationSweep.lean) propagates lower bounds for
\(P Q_i(x)\) across successive rows. [DilationSweepCorner](A211384DilationSweepCorner.lean)
applies this to the earlier corner test.

At the first failed row \(i\) with \(P>1\), put \(A=a(i),\ c=\gcd(A,P)\),
\(g=\gcd(a(x),a(x-1)),\ D=(A/c)/\gcd(A/c,(a(x)/g)(a(x-1)/g))\).
[DilationReduced](A211384DilationReduced.lean) and
[DilationBudget](A211384DilationBudget.lean) give
\(P+DP<J(i)\) and \(AcD\le(J(i)-P-DP)(J(i)-P)\).
[DilationOrdered](A211384DilationOrdered.lean) rounds the three successive
quotients to the required multiples. [DilationDescent](A211384DilationDescent.lean)
combines these tests with the two witnesses above.

### A prime factor of at least 191 at every bad step

[UniversalPair190](A211384UniversalPair190.lean) proves that one of
\(n,n-1\) has a prime divisor **at least 191** for every bad \(n\).
If both were 190-smooth, an even term at the even index would restrict
the odd index to \(c p^k\) with \(p\in\{59,73,109,127\}\) and \(k\ge3\).
Otherwise the even index has the form \(2c\cdot167^k\) with sixteen
possible cofactors. [UniversalPure](A211384UniversalPure.lean) treats
pure powers. For mixed powers the certificates separate the two indices
by sets of residues closed under multiplication by the allowed primes.
There is no exponent cutoff.

For an even bad \(n\) with \(6\mid a(n)\) and \(5a(n-2)<4a(n-1)\),

* If \(n-1\) is 126-smooth, then \(n\equiv6\bmod12\) and a prime above
  750 divides \(n\), by [UniversalMixed](A211384UniversalMixed.lean).
* If both indices are 262-smooth, then \(n-1\ge2^{100}\) and
  \(p^5\mid n-1\) for some \(p\) among 47, 59, 73, 109, 127, 193,
  197, 211, 229, 233, by [UniversalPair262](A211384UniversalPair262.lean).
  For \(n=2d,\ Q_2(d)=2\) the jump condition is equivalent to
  \(8a(d)>5Q_2(d-1)a(d-1)+4\).

When instead the even index \(e\ge5000000\) has odd term and the two
neighbouring indices are 810-smooth with coprime terms,
[UniversalEvenOdd](A211384UniversalEvenOdd.lean) gives \(e\ge2^{128}\)
and \(p^{12}\mid e\) for a prime among 47, 167, 277, 283, 317, 419,
431, 463, 569, 673, 787.

### Removing seven in the 25q case

With the preceding hypotheses, \(7=a(5)\) divides \(S\), whereas
\(2Q_2(m)a(m)=31S+1\). This excludes seven without a size cutoff.
[TriFiveGap](A211384TriFiveGap.lean) leaves eleven or fifteen.
In the latter case \(30a(m)=31S+1\), and **\(Q_3(i)=16\) throughout
\(s\le i\le m\)**. The endpoints have this quotient, and
\(16a(m)<17a(s)\) leaves no room for an intermediate change.

### What a first crossing would require of all cofactors

For \(d\ge7\) with \(Q_2(d)=2\), [TriCofactors](A211384TriCofactors.lean)
gives a crossing along an odd prime strictly before \(d\) if
\(a(d)\le2a(d-1)\), or if \(d\) is even and \(a(d)\le3a(d-1)\).
Without a prior crossing, \(a(d)=M(d)\). Every factorization \(d=pz\)
with \(8\le z<d\) then satisfies \(2Q_p(2z)\le Q_p(z)\),
strengthened to \(3Q_p(2z)\le Q_p(z)\) for odd \(z\).

For \(d=2pq\) with odd primes, allowing \(p=q\), let
\(R(p,q)=Q_2(p)/\gcd(Q_2(p),Q_q(p))\) and
\(F=\operatorname{lcm}(R(p,q),R(q,p))\).
The absence of a prior crossing implies \(Q_2(pq)=F\ge6\) and
\(Q_2(2p)Q_2(p)\mid 2FQ_q(p)\), with the same divisibility on
interchanging \(p,q\). If both \(Q_2(2p),Q_2(2q)\) are multiples of
three, then \(3F\mid\operatorname{lcm}(Q_2(p),Q_2(q))\) and both
\(Q_q(p),Q_p(q)\) are multiples of three. A crossing alone does
not imply a bad step.

### A second set of quotients when the predecessor is 25q

Continue in the least bad \(4m\) case with \(4m-1=25q\),
\(a(2m)=2a(2m-1)+1,\ Q_2(2m)=2,\ m\ge13\).
Set \(r=(2m-1)/3,\ u=2r,\ T=Q_2(m)\). These are integers.
[TriSixth](A211384TriSixth.lean) gives

| \(T\) | Possible pairs \((Q_2(u),Q_3(u))\) |
| --- | --- |
| 11 | \((7,10),(9,13)\) |
| 15 | \((9,13),(12,17)\) |

Indeed \(a(3u)=3a(2m-1)\) and \(3s<2u<3m\) give two narrow
ratio bounds. Neither 7 nor, at \(T=15\), 5 can divide \(Q_3(u)\).

If \(T=15\) and \(r\) is prime, [TriSixthPrime](A211384TriSixthPrime.lean)
forces the pair \((9,13)\) by bounding \(M(3r)\) and the multiplier.
[TriSixthFour](A211384TriSixthFour.lean) then gives
\[
 Q_2(r)=12,\quad Q_3(r)=52,\quad Q_4(r-1)=Q_4(r)=108,\quad
 Q_2(r-1)\in\{9,12\}.
\]
The alternative \(Q_3(r)=13\) forces an odd quotient 27 at both
fourth multiples. Since \(a(r)=a(r-1)+1\), both fourth multiples
cannot have even terms in that case.

### Restrictions from a prime one or two places before the smaller index

Take \(26\le y\le x\), \(xy\le n\), \(P=J(x)J(y)\), \(J(y)>1\) and
\(P a(n)\le a(x)a(y)\). For \(z=x,x-1\) and each \(0<i<y\), put
\(g=\gcd(a(z),a(i))\). [DilationPrimeBand](A211384DilationPrimeBand.lean) gives
\[
 P a(i)+P(y-i+1)g\le a(y)g.
\]
If \(a(z)=q^j c\) for a prime \(q\), and \(y-1\) is prime, then
**\(c\ge P\)** by [DilationNearPower](A211384DilationNearPower.lean).
Indeed either \(a(y-1)\) or \(a(y-2)\) is coprime to \(q\), so its
gcd with \(a(z)\) divides \(c\). A smaller cofactor gives descent under
the corner test in [DilationNearCorner](A211384DilationNearCorner.lean).
Even without a prime at \(y-1\), neither predecessor term can be a
prime power by [DilationTwinPower](A211384DilationTwinPower.lean).

If \(a(x)=q^j\), every prime \(3\le i<y\) gives
\(P(a(i)+y-i+1)\le a(y)\). A prime at \(y-2\) thus forces
\(a(y-1)=M(y-1)\ge P(a(y-2)+2)\). For \(y\ge50\),
\(y-1\) can be neither a prime power nor any of \(2r,4r,8r,16r\)
for prime \(r\). See [DilationPrimeReset](A211384DilationPrimeReset.lean),
[DilationPowerExclude](A211384DilationPowerExclude.lean) and the
unaligned descent test [DilationPowerOffset](A211384DilationPowerOffset.lean).

### Discarding prime factors at any number of maximal proper divisors

Write \(Q_k(d)=a(kd)/a(d)\), \(d=hm\) with \(h\) prime,
\(a(d)=R M(d)\), and \(V=Q_k(d)\). At each prime \(\ell\) choose a
maximal proper divisor \(e=d/q\) attaining the full exponent in \(M(d)\).
Then \(v_\ell(Q_k(e))\le v_\ell(VR)\), since
\(Q_k(e)a(e)\mid VR M(d)\). See [TriSelect](A211384TriSelect.lean).

For each such \(e\ne m\), put \(U_e=Q_k(e)/\gcd(Q_k(e),VR)\).
The condition `Cut` asks for \(a(e)\mid a(m)b U_e^{j_e}\) for some
exponent \(j_e\) at each deletion. The selected divisor for \(\ell\)
has \(\ell\nmid U_e\), so these tests imply \(M(d)\mid a(m)b\) and
\(Q_h(m)\mid Rb\). One can use any multiple of \(VR\) in the test.
See [TriDiscard](A211384TriDiscard.lean) and [TriCut](A211384TriCut.lean).

For a bad \(kd\), \(k,m\ge2,\ d\ge26\), this gives descent when the
window is below \(2Q_k(d-1)\) and \(bQ_k(d-1)\le Q_h(m)\).
For a fall \(Q_2(d-1)>Q_2(d)=2,\ d\ge8\), use \(VR=4\) in the
test as a common multiple. Before a first counterexample through
\(2d\) the bound at scale four and strict growth between multiples
force \(h+2\lfloor h/2\rfloor<Q_h(m)\). Thus for positive \(b\)
descent follows if \(2b\le h+2\lfloor h/2\rfloor\). It also follows
if \(b\le h+2\lfloor h/2\rfloor\) and either \(Q_2(d-1)>3\) or
\(a(d)>2a(d-1)\). This second test covers \(d=9q\) for every
prime \(q\), using \(h=3,\ b=Q_3(3)=5\).
[TriCost](A211384TriCost.lean) assumes no alignment or congruence test.
It does require the stated bounds.

### Stronger effective bounds using the cost of each quotient increase

[UniversalDynamic](A211384UniversalDynamic.lean) accounts for a forced
rise to a quotient at most \(u\) by a growth factor \(u/(u-1)\).
At a larger quotient it increases the comparison level by three.
[UniversalRange](A211384UniversalRange.lean) and the subsequent
certificate files verify 150 suitable primes per interval.
[UniversalGrowth](A211384UniversalGrowth.lean) proves
\(2928a(m)<10a(z)\) when \(600\le m\le 2^{128}\) and \(10m\le3z+6\).
A smaller set of ten primes per interval also gives \(20a(m)<a(3m)\).

* [UniversalProduct](A211384UniversalProduct.lean) gives
  \(a(x)a(y)<2a(xy)\) for \(1\le x\le1763,\ y\ge1,\ xy\le2^{128}\).
  In this product range [UniversalDescent](A211384UniversalDescent.lean)
  eliminates the light pair alternative in the corner test if either
  coordinate is at most 1764. Its offset test permits the outside prime
  on either side of the composite divisor in size.
  [UniversalJoint](A211384UniversalJoint.lean) gives \(p>1139\) when
  \(a(pq)=M(pq),\ p,q\) prime, \(p\ge4,\ 5000000<pq\le2^{128}\).
* At a fall \(Q_2(n)=2<Q_2(n-1)\) with \(8\le n\le2^{128}\),
  [UniversalProngs](A211384UniversalProngs.lean) gives
  \(108a(m)<M(n)\) and \(n^4 a(m)<12m^4 M(n)\) for \(0<m,\ 5m\le3n\).
  [UniversalRaised](A211384UniversalRaised.lean) excludes **every**
  \(n=p^2q\) with primes \(p\le23\) and \(q\), and also excludes
  \(2^j q,\ 3^j q,\ 5^j q\) for \(1\le j\le8,4,3\) respectively.
* For \(26\le d\le2^{129}\) with \(2d\) bad,
  \(a(d)=2a(d-1)+1,\ Q_2(d)=2\),
  [UniversalEdge](A211384UniversalEdge.lean) raises the two lower
  bounds to **\(Q_2(d/2)\ge371,\ Q_3(d/2)\ge372\)**.
  These numerical bounds rely on the finite prime coverage.

### No fall at nine or twenty-seven times a prime

For **every** \(m\ge200\), [DilationSixthGlobal](A211384DilationSixthGlobal.lean)
proves \(21a(m)<a(6m)\). Above \(2^{128}\), a sharpened Chebyshev estimate
gives 201 primes \(m<t<6m/5\) by
[DilationSixthPrimes](A211384DilationSixthPrimes.lean).
If \(a(6m)\le21a(m)\), each prime forces an increase of at least \(a(m)\)
in the sum of the terms at scales 2, 4 and 5. Otherwise all three
quotients would stay constant across this prime, contrary to
[DilationSixthStable](A211384DilationSixthStable.lean). Even 64 such
increases exceed the available sum. Below the threshold the earlier
fourfold bound suffices.

Take \(n=9q\) or \(27q\) with \(q\) prime. If \(Q_2(n)=2\), then
\(Q_3(n/3)\ge11\). Suppose \(a(n)=R M(n)\) with \(R\in\{1,2\}\).
The cofactor test at \(h=3\) gives \(Q_3(n/3)\mid Rb\).
For \(9q\), take \(b=Q_3(3)=5\). For \(27q\), the raw contribution
is \(Q_3(9)=12\), but \(Q_2(27)=8\), so the test allows removing
both factors of two and taking \(b=3\). Both bounds are too small.
Thus [TriNineFull](A211384TriNineFull.lean) proves
\[
 Q_2(n)=2 \implies Q_2(n-1)=2,\quad 2M(n)<a(n),\quad
 2a(n)\le3a(n-1).
\]
This excludes a fall with no upper cutoff, residue, alignment,
or assumption on prior bad indices. It allows a continuation of a
previous stretch of doubling quotient two.

### Simultaneous increases at several scales

For \(m\ge2^{128}\) and \(47dm\le40n\), if \(a(n)\le Ha(m)\)
and \(dH\le100000\), [DilationSteady47](A211384DilationSteady47.lean)
finds a prime \(t>m\) with \(dt<n\) at which all the quotients
\(Q_k(t-1)=Q_k(t)\) for \(1\le k\le d\).
At this prime \(a(k)\mid Q_k(t)\), the quotients increase strictly
with \(k\), and divisibility of indices gives divisibility of quotients.
[DilationGrid47](A211384DilationGrid47.lean) turns lower bounds on the
last quotient into lower bounds on \(a(n)\).
Together with the earlier fourfold estimate this yields, for every \(m\ge200\),
\[
  a(10m)>36a(m),\quad a(19m)\ge217a(m),\quad a(31m)\ge451a(m).
\]

If \(Q_2(hm)=2,\ hm\ge8\), then \(Q_h(m)>3h\) whenever \(h\ge3\),
and **\(Q_h(m)>10h\)** whenever \(h\ge10\).
There is no upper cutoff or minimality condition.
[DilationGridCut](A211384DilationGridCut.lean) also proves
\(2Q_h(m)\ge217^j\lfloor2h/19^j\rfloor\) when
\(m\lfloor2h/19^j\rfloor\ge200\).
Thus when \(a(hm)\) is the first or second multiple of its modulus,
every prime divisor \(h\ge11\) requires \(b>5h\) in the positive
cofactor test above. See [DilationGridDescent](A211384DilationGridDescent.lean)
and [DilationGridStrong](A211384DilationGridStrong.lean).

### Earlier falls from a prime quotient of the modulus

Write \(n=pqz\), \(p,q\) prime, \(p\ge5\), and suppose \(z>0\)
is supported on those primes. If \(U=M(n)/a(qz)\) is prime,
\(Q_2(n)=2\) and \(a(n)=rM(n)\) with \(r\le2\), then
**\(Q_2(qz)\mid2r\)** by [TriPrimeCost](A211384TriPrimeCost.lean).
In fact \(4a(2qz)<a(2n)=2rUa(qz)\) excludes the factor \(U\).
If \(qz\ge8\), at a first fall at \(n\) one must have
\(r=2,\ Q_2(n-1)=3,\ Q_2(qz)=4\) by
[TriTopReset](A211384TriTopReset.lean).

At a fall at \(25q\) for any prime \(q\), \(M(25q)=31a(5q)\).
Either a fall strictly below \(5q\) starts a stretch of quotient two
through \(5q\), or
\(a(25q)=62a(5q),\ Q_2(25q-1)=3,\ Q_2(5q)=4,\ Q_2(5q-1)\le5\).
[TriFiveBelow](A211384TriFiveBelow.lean) gives a smaller fall in the
first alternative. This alone does not give a smaller bad index.

### Product bounds from the greedy multipliers

Put \(F(j)=a(j)/M(j)\). For any \(p>0\), if \(a(p)\) is coprime to
\(F(j)\) for \(2\le j\le\max(2,\lfloor k/2\rfloor)\), then
\(a(k)a(p)\le a(kp)\). For odd prime \(p>k\), one can omit the
checks at \(j\mid p-1\). See [UniversalLoss](A211384UniversalLoss.lean).

At \(2\le k<p\) with \(p\) an odd prime,
\(G=a(k)-a(k-1)\ge2\) and \(Q_k(p)G\le a(k)\), some \(6\le i<k\)
has a proper divisor \(j\ge3\) with \(j\nmid p-1\),
\(\gcd(F(j),a(p))>1\) and \((i/j)(a(j)+M(j))<a(i)\).
Also \(M(i)\) contains distinct prime factors from \(a(p)\) and
\(a(p-1)\). [UniversalFiber](A211384UniversalFiber.lean) uses the
first change in the multipliers at a divisor of \(k\) to strengthen
the offset descent test using a common factor of \(Q_k(p),Q_k(p-1)\).

### Excluding the entire exact case with predecessor 25q

If \(2d\) is bad, \(Q_2(d)=2\) and \(2d-1=25q\) for prime \(q\),
then **\(a(d)\ne2a(d-1)+1\)** by
[UniversalFive](A211384UniversalFive.lean), with no upper cutoff
or minimality hypothesis.

Suppose equality holds. Put \(d=2m,\ s=5q,\ S=a(s)\).
The earlier bounds force \(a(3s)=16S,\ a(4s)=18S,\ 2a(2m)=31S+1\).
Choose a prime \(559s/500<t<m\) across which the first four
quotients stay constant. The third and fourth quotients must be
16 and 18 since they are multiples of 4 and 6 and their ratio
is restricted by the growth available. Hence \(4a(4t)<81S\).
A second prime \(u\) with \(4s<3u<4t,\ 2m<2u<3s\) keeps the
first three quotients constant. Now \(W=Q_2(u),V=Q_3(u)\) satisfy
\(3\mid W,\ 4\mid V,\ W<16,\ 9/8<V/W<4/3\), impossible.

[ShortSample](A211384ShortSample.lean) supplies the primes using
**100001 primes in \((m,19m/17)\) for every \(m\ge2^{127}\)**.
The proof uses an integer linear combination of Chebyshev weights.
With \(w(t)=t-\lfloor t/2\rfloor-\lfloor t/3\rfloor-\lfloor t/5\rfloor+
\lfloor t/30\rfloor\), [ShortData](A211384ShortData.lean) lists
170 signed coefficients for \(w(\lfloor n/d\rfloor)\).
[ShortBound](A211384ShortBound.lean) checks the sum is at most
10000 on \(17\le n<19\) and nonpositive elsewhere below 68000.
The check only needs multiples of 17 and 19. Above the cutoff
the positive coefficients sum to 464419. Summing with von Mangoldt
weights at \(n=\lfloor z/i\rfloor\), [ShortSupply](A211384ShortSupply.lean)
uses the factorial estimate to prove
\(z\le10000(\psi(z/17)-\psi(z/19))\) for \(z\ge10^{37}\) divisible
by \(68736996641738086633110563424000\).
[ShortMass](A211384ShortMass.lean) removes the rounding and prime power
errors. No numerical optimization result is assumed by the proof.

### Sampling on an interval of ratio \(10/9\)

The stronger bound in `A211384Tenth.sample` replaces \(19d m\le17n\)
with \(10d m\le9n\) while retaining the same size threshold \(m\ge2^{127}\)
and budget \(dH\le100000\). There are also at least 100001 primes in
\((m,10m/9)\). The proof reuses the earlier Chebyshev weights with 183 new
integer coefficients. Lean checks their combined value at the multiples
of 9 and 10 below 31500, interpolates between these points, and bounds
the full tail. The floating-point search for coefficients is external
to the proof.

### A lower bound at ten times any index

For every \(m\ge200\) we have \(80a(m)<a(10m)\). On a steady grid the
ninth multiplier is divisible by 20 and is at least 60. The value 60
would force a constant tripling multiplier of 5 at the intervening
indices, contradicting divisibility. The \(10/9\) interval now fits
the entire grid below \(10m\). Consequently \(Q_2(5m)=2\), \(5m\ge8\)
requires \(Q_5(m)\ge41\). At \(25q\) for a prime \(q\) this rules out
\(Q_2(25q)=2\) together with \(a(25q)=M(25q)\). A drop to two from a
larger value forces \(a(25q)=62a(5q)\) and \(Q_2(25q-1)=3\).

### An unaligned bound for all jumps before a bad double after \(25q\)

Suppose \(2d\) is bad, \(Q_2(d)=2\), and \(2d-1=25q\) with \(q\) prime.
[The jump bound](A211384TenthJump.lean) gives
\(24a(2d-1)<31a(2d-2)\) and
\(48a(d)<31Q_2(d-1)a(d-1)+24\).
In particular \(Q_2(d-1)\le3\) forces **\(a(d)<2a(d-1)\)**.
There is no minimality or residue hypothesis.

Write \(s=5q\) and \(S=a(s)\). If \(5a(2d-2)<4a(2d-1)\), then
\(s>2^{128}\), \(a(2d-1)=31S\), and
\(24S<a(2d-2)<124S/5\). The remaining pair of multipliers
\((Q_3(s),Q_4(s))\) is \((16,18)\). The pair \((16,24)\)
fails at a steady prime in \((4s/3,3s/2)\). For \((20,24)\) use
two such primes \(9s/8<t<5s/4\) and \(3s/2<u<5s/3\).
Comparing \(a(2u)\) with \(a(3t)\) contradicts the allowed ratios.
The earlier two-interval argument with the new threshold \(24S\)
then gives the strict lower bound.

### Descent at every drop with \(a(n)\le70a(\lfloor n/5\rfloor)\)

[ShortDescent](A211384ShortDescent.lean) proves the following statements
without a residue condition, a size cutoff or a bound on the number of
prime factors.

* If \(n\ge7,\ Q_2(n)=2,\ 4a(n-1)\le3a(n)\) and there is no bad index
  below \(2n\), then \(70a(\lfloor n/5\rfloor)<a(n)\).
* If \(n\ge8,\ Q_2(n-1)>2=Q_2(n)\) and
  \(a(n)\le70a(\lfloor n/5\rfloor)\), there is a bad index below \(2n\).
* **A drop at \(25q\) for any prime \(q\) forces a bad index below
  \(50q\)**. Indeed the earlier fivefold calculation gives
  \(a(25q)=62a(5q)\). The result still allows \(Q_2(25q)=2\) when
  \(Q_2(25q-1)=2\).

Here is the key obstruction. A steady prime \(t\) with
\(n<5t,\ 9t<2n\) must have \(Q_9(t)\in\{80,100,120\}\) under the
negation of the first conclusion. A second steady prime between
\(2t\) and \(9t/4\) rules out 100, using the large jump at \(n\).
Divisibility at interior indices such as \(3t-1\) and \(9t-3\)
forces \(t\equiv1\bmod 12\). The seventh and eighth rows then force
\(t\equiv1\bmod36\).

[ShortAmplify](A211384ShortAmplify.lean) uses the terms at 72, 108,
144 and 216 to prove \(655200\mid a(t-1)\). In row \(i\) the two
endpoint values differ by \(Q_i(t)\). If a divisor of an interior index
has term divisible by \(b\mid655200\), then \(b<Q_i(t)\).
[ShortModulus](A211384ShortModulus.lean) uses these tests to force
\(t\equiv1\bmod5,7,13\), hence \(t\equiv1\bmod16380\).

Finally, for \(m=\lfloor n/5\rfloor\ge2^{128}\), primes in that class
in \((m,10m/9]\) contribute at most \(m/6000\) to the sum of their
logarithms. This follows by extracting a factorial from a product
in the progression. The earlier prime interval bound leaves over
100001 primes outside this class. [ShortAPSample](A211384ShortAPSample.lean)
selects one that is steady on all nine rows, a contradiction.
Smaller \(m\) are handled by the effective growth bound.

### Prime samples in two residue classes

For \(m\ge2^{127}\) the interval \(m<t<6m/5\) contains at least
100001 primes \(t\equiv 2\pmod3\) and at least 100001 primes
\(t\equiv 3\pmod4\), counted separately. The proofs use finite sums
of the two real characters and checked logarithmic estimates. If
\(6dm\le5n\), \(a(n)\le H a(m)\) and \(1\le d\), \(dH\le100000\),
either class can therefore supply a prime with all \(d\) quotients
constant across the step from \(t-1\) to \(t\).

In class \(3\pmod4\), a constant third quotient is at least eight.
This gives \(8a(m)<a(n)\) for \(18m\le5n,\ m\ge2^{127}\).
In particular \(Q_4(m)\ge9\) for **every** \(m\ge200\), using the
finite-range inequality below the threshold. This last statement
needs no hypothesis about earlier bad indices.

### Common index factors in product descent

Write \(H=a(xy)/\mathrm{lcm}(a(x),a(y))\). For positive indices,
\(H\ge\gcd(x,y)\), so equality \(a(xy)=\mathrm{lcm}(a(x),a(y))\)
forces coprimality. For \(\mathrm{lcm}(x,y)\ge200\), the stronger
\(H\ge r81^j\) holds whenever \(r10^j\le\gcd(x,y)\).
At a first threshold failure, \(x=md,\ y=ke,\ mk>1\) imply
\((H+1)Q_{mk}(de)\le H Q_m(d)Q_k(e)\).

Write \(P=J(x)J(y)\) for the product of the two increments.
If \(26\le y\le x,\ y\) composite, \(xy\le n\) and \(P a(n)\le a(x)a(y)\),
then \(y\) is bad and strictly earlier as soon as
\(\gcd(a(x-1),a(y-1))\le P\gcd(x-1,y-1)\).
The stronger decade estimate applies to this gcd test too.
The modules also give simultaneous restrictions on four adjacent terms
and on small cofactors of prime powers. For instance, in the remaining
light-pair case with odd \(x\), even \(y\), \(J(y)>1\) and
\(a(y)=q^j c,\ c\le J(y)\) for prime \(q\), one must have \(q=3\),
\(\gcd(x-1,y)=2\) and \(a(p)\mid a(x)\) at every odd prime \(p\mid y\).

### Growth on shorter intervals

The character estimates now give 100001 primes in the second class modulo
three between \(m\) and \(9m/8\), and in the third class modulo four
between \(m\) and \(7m/6\), for \(m\ge2^{127}\). In the first class
a steady fourth quotient cannot be twelve. That would force
\(a(2t-1)=6a(t-1)+3\), which is odd even though \(3\mid 2t-1\)
and \(a(3)=4\).

* [ShortNinthGrowth](A211384ShortNinthGrowth.lean) proves
  \(18a(m)<a(n)\) unconditionally if \(m\ge2^{128},\ 9m\le2n\).
  Before the first bad index it also gives \(6a(m)<a(n)\) when
  \(m\ge2^{127},\ 9m\le4n\).
* [APQuarter](A211384APQuarter.lean) uses simultaneous sampling at
  \(t\) and \((3t-1)/2\). It proves \(12a(m)<a(n)\) for \(m\ge2^{127}\)
  and \(63m\le16n\) if there is no bad index below \(n\). In particular,
  \(Q_4(m)\ge13\) for every \(m\ge200\) with no bad index below \(4m\).

### Descent without a jump or factorization hypothesis

[ShortFreeTen](A211384ShortFreeTen.lean) strengthens the earlier drop
argument. **If \(m\ge600\) and no bad index lies below \(10m\),
then \(160a(m)<a(10m)\).** Consequently, for **any** \(n\ge7\)
with \(Q_2(n)=2\) and \(a(n)\le80a(\lfloor n/5\rfloor)\) there is a
bad index strictly below \(2n\). There is no assumption on \(n-1\),
on the number of factors of \(n\), or on residues of those factors.

The proof starts with [APQuarterStrong](A211384APQuarterStrong.lean).
Before the first bad index \(Q_4(m)\ge17\) for \(m\ge200\), and 17
is excluded since this quotient factors into two integers at least two.
On the nine steady rows at \(t\), \(6Q_4(t)<Q_9(t)\) and
\(18Q_2(t)<Q_9(t)\). Below 160, divisibility now leaves just
\(Q_9(t)=120,\ Q_4(t)=18,\ Q_3(t)=12,\ Q_2(t)\in\{3,6\}\).
The interior terms force \(t\equiv1\bmod36\), then
\(131040\mid a(t-1)\). This suffices for the tests modulo 5 and 7.
Now \(210\mid t-1\) supplies \(655200\mid a(t-1)\), which gives the
remaining test modulo 13. The prime interval estimate supplies a
steady prime outside the forced residue class.

This leaves faster growth as a possibility. A lower growth bound
alone does not imply descent for all bad indices.

### Every drop at \(49q\)

[ShortSevenDescent](A211384ShortSevenDescent.lean) proves
\(Q_2(49q-1)>2=Q_2(49q)\Rightarrow\mathrm{Earlier}(98q)\) for
every prime \(q\). First, twelve steady rows give
\(200a(m)<a(n)\) for \(m\ge600,\ 40m\le3n\) before any bad index.
For \(m=7q\) this eliminates the first multiple of the modulus.
The second would force \(a(7m)=200a(m)\), \(a(14m)=400a(m)\) and
\(\gcd(a(m),100)=1\). Divisibility fixes \(Q_{12}(m)=320\).
Overlapping samples above \(4m\) and \(5m/2\) then force a fourth
quotient strictly between 36 and 54 and divisible by 18. This is
impossible. The final contradiction applies to arbitrary multiples
\(m\) of seven under the same coprimality and quotient assumptions.

### A quadratic obstruction at every prime divisor

[ShortEveryCut](A211384ShortEveryCut.lean) works for any \(n\ge8\)
with \(Q_2(n-1)>2=Q_2(n)\). If there is no bad index below \(2n\),
**simultaneously for every prime \(p\mid n\)**,

\[
 Q_p(n/p)>2p^2,\qquad M(n)>p^2 a(n/p).
\]

In particular, a single proof of \(\mathrm{Cut}(p,2,n/p,2,2,b)\)
with \(1\le b\le p^2\) gives descent. There are no lower cutoffs on
\(p\) or \(n/p\). The first inequality only requires \(Q_2(n)=2\),
even when \(Q_2(n-1)=2\). The theorem for a general run identifies the
entry where both inequalities must hold. For even \(n=2m\), the
quotient \(Q_2(m)\) is at least nine. In particular a drop at any of
\(2q,4q,8q,16q\) for prime \(q\) with \(n\ge8\) gives descent, by
[ShortBinary](A211384ShortBinary.lean).

The growth estimate in [APPowerBest](A211384APPowerBest.lean) gives
\((10z)^{11}a(m)^5\le(20m)^{11}a(z)^5\) before the first bad index
for \(600\le m\le z\). [ShortSquareAll](A211384ShortSquareAll.lean)
uses shorter intervals and induction to give \(a(hm)>h^2 a(m)\)
already for \(h\ge20,\ m\ge600\). At smaller complementary factors,
the verified table up to 600 and the lower bound \(n>2500000\)
complete the proof. At smaller prime divisors, use the fourth, sixth,
tenth, fourteenth and sixteenth estimates separately.

The proof still requires control of the simultaneous cofactors to
obtain the indicated Cut bound. It does not supply that bound at
every drop.

### Recovering the modulus from earlier quotients

For \(n=pm\ge8\) with \(p\) prime, write \(D(u,v)=u/\gcd(u,v)\). For each
prime \(q\mid m\) different from \(p\), set \(x=m/q\) and form
\[
 L_j=\mathop{\rm lcm}_{q\mid m,\ q\ne p}
 D\left(D(Q_p(x),Q_q(x)),D(Q_2(px),4)^j\right).
\]
All indices used are at most \(n\). The lcm of an empty family is one.
In general \(a(m)L_j\mid M(n)\). At a drop \(Q_2(n-1)>2=Q_2(n)\),
the reverse divisibility also holds for **every** \(j\ge0\). The proof
applies the simultaneous divisor bound to this explicit lcm. Thus any
loss \(L_j\ne L_0\) rules out the drop, and \(L_j\le p^2\) gives an
earlier bad index below \(2n\). The test allows arbitrarily many prime
divisors and imposes no congruence restriction on them.

For \(a(n)=2a(n-1)+1\) and \(Q_2(n)=2\), oddness forces \(a(n)=M(n)\).
Even without a condition on \(Q_2(n-1)\), we get \(L_j=Q_p(m)\) for
every \(j\). Here the descent threshold improves to \(L_j\le2p^2\).
The missing step is to force loss or a small lcm for some prime divisor.
See `ShortLowerTerms` and `ShortExactCut`.

### Further restrictions at binary multiples and prime squares

Suppose \(n=cq\), where \(q\) is prime, \(Q_2(n-1)>2=Q_2(n)\),
and there is no bad index below \(2n\). The next three binary cases
have the following necessary conditions.

| \(c\) | \(Q_2(n/2)\) | Additional conditions |
| --- | --- | --- |
| 32 | 10 | \(Q_2(n-1)=3,\ 7\mid Q_q(16),\ 5\nmid Q_q(16)\) |
| 64 | 14 or 28 | \(9\mid Q_q(32),\ 7\nmid Q_q(32)\) |
| 128 | 18 | \(M(n)=9a(n/2),\ Q_2(n-1)=3,\ Q_3(n/2)=27,\ 8\mid Q_q(64)\) |

For a bad odd prime square \(p^2\), put \(j=(p-1)/2,\ b=pj,\ e=b+j\),
\(F=a(j),\ Y=a(p-1),\ H=\mathrm{scale}(p),\ \Delta=a(e)-a(b)\).
Either \(a(p^2)=a(p(p-1))+a(p)\) and \(Q_2\) is constant on
\([b,e]\), or both inequalities hold
\[
 F(F+2)\le H\Delta,\qquad
 (Y+2)F^2+2\Delta F\le H\Delta(\Delta+F).
\]
If the first identity fails or the endpoint quotients differ, then
\(H\Delta\le2F^2\) forces \(Q_k(dp)\mid Q_k(d)\) for every \(kd=j\).
If also \(p\ge5\) and \(j+1\) is prime, this sharpens to
\(H\Delta=F(F+2)\) and \(\Delta+F=Y\).
See `ShortBinaryTwo`, `ShortBinaryHigh` and `UniversalSquareRise`.

### Arbitrary jump size and dilation

The same calculation works for any \(n=pm\ge3\) with \(p\) prime.
Let \(k\ge1,\ V=Q_k(n)\) and take the actual greedy multiplier
\(R=1+\lfloor a(n-1)/M(n)\rfloor\). Replace \(D(Q_2(px),4)\)
in the formula for \(L_j\) above by \(D(Q_k(px),VR)\). Then
\[
 M(n)=a(m)L_j,\qquad Q_p(m)=R L_j
\]
for all \(j\), without an alignment condition, a prescribed jump size
or a bound on the number of prime factors. For a proposed value \(V\),
the calculation uses indices strictly below \(kn\) when \(k\ge2\).

If \(p\ge20,\ m\ge600,\ k\ge2\), the test \(R L_j\le p^2\)
implies an earlier bad index below \(kn\). In particular, before a
first failure, for every positive \(b\) with \(Rb\le p^2\) and
every \(j\), at least one prime \(q\mid m,\ q\ne p\) has a residual
that does not divide \(b\). The witness may vary with \(b\) and \(j\).
For \(Q_2(n)=2\) and \(n\ge7\), the stronger \(R L_j\le2p^2\)
suffices for descent below \(2n\) with no cutoffs on \(p,m\).
These are conditional tests. The recovery identity alone supplies
no upper bound for \(L_j\). See `ShortAnyJump`.

### What simultaneous recovery can detect at three primes

For \(n=pqr\) with primes \(p,q,r\), [TripleTest](A211384TripleTest.lean)
gives an exact criterion for \(Q_2(n)=2\). It requires
\[
  a(2pq),a(2pr),a(2qr)\mid 2a(n),\qquad a(2n-1)<2a(n).
\]
The three divisibilities ensure that \(2a(n)\) is an allowed multiple
at \(2n\). The strict inequality ensures that it is still available.
An analogous equivalence holds using all prime deletions at every \(n\ge3\).

[TripleLocal](A211384TripleLocal.lean) proves all the recovery identities
for a proposed value \(V\) just from
\(a(k(n/p))\mid VRM(n)\) for every prime \(p\mid n\). In particular
recovery with \(V=2\) cannot by itself detect a failure of the inequality
at \(2n-1\).

At \(n=78=2\cdot3\cdot13\), we have \(a(n)=14400=2M(n)\),
\(3a(77)<2a(78)\), and all three divisibilities hold. For **every**
exponent \(j\), the recovered quotients \(2L_j\) at \(p=2,3,13\) are
\(18,64,1200\) respectively. All three exceed \(2p^2\).
Yet \(a(100)>2a(78)\) and \(Q_2(78)=34\).
[TripleBarrier](A211384TripleBarrier.lean) checks this with the kernel.
Thus a proof by these local tests needs an additional condition, such
as control of the preceding quotient, or an argument excluding such
configurations at large indices. This example is not a drop to two.

### Two simultaneous quotients at a product of three primes

Let \(n=pqr\) and suppose \(Q_2(n-1)>2=Q_2(n)\).
The primes need not be odd or distinct. Put
\(U=Q_2(pr),\ V=Q_2(qr),\ t=Q_2(r),\ F=a(pq)/M(pq)\) and
\[
 C=\frac{a(pq)}{\gcd(a(pq),\mathrm{lcm}(a(pr),a(qr)))},\quad
 S(x)=\gcd(Q_p(x),Q_q(x)),\quad
 H=\gcd(t,\mathrm{lcm}(Q_p(r),Q_q(r))).
\]
[OddTripleJoint](A211384OddTripleJoint.lean) gives
\(\gcd(U,V)\mid4C\mid4F\). The stronger coupled constraints in
[OddTripleCoupled](A211384OddTripleCoupled.lean) and
[OddTripleGrowth](A211384OddTripleGrowth.lean) are
\[
 t\mid4CH,\qquad UV S(r)\mid4C t S(2r)\mid(4C)^2 H S(2r).
\]
When \(q\le2p\) this gives \(bS(r)<H S(2r)\) for every integer
\(b\ge0\) with \((4F)^2 b\,a(pr)<a(2qr)\), by monotonicity
between \(qr\) and \(2pr\).

### Intervening multiples after recovery

For \(n=hm\), each \(Q_i(m)\) must be a multiple of
\(\mathrm{lcm}_{q\mid m,\ q\ \mathrm{prime}} D(a(i(m/q)),a(m))\)
where \(D(u,v)=u/\gcd(u,v)\). Starting at the recovered value \(T=Q_h(m)\),
round strictly up to such a multiple at each successive row.
[EvenTripleRows](A211384EvenTripleRows.lean) proves that, for \(Q_2(n)=2\),
the result after \(j<h\) rows plus \(h-j\) is at most \(2T\).
Only terms up to \(n\) enter these row divisors.

For \(n=2pq,\ a(n)=R M(n),\ Q_2(n)=2\), put
\(C=D(a(2p),\mathrm{lcm}(a(2q),a(pq)))\).
[EvenTripleOverlap](A211384EvenTripleOverlap.lean) and
[EvenTripleBand](A211384EvenTripleBand.lean) show that \(ur\ge pq,\ vr\ge2q,\ uvr<4pq\)
force
\[
 \gcd(a(pq),a(2q))< 2RC\gcd(a(ur),a(vr)).
\]
At a drop at \(6q\), \(C=1\) and \(R\le2\). In particular this test
works at every \(2q/3\le r<4q/5\) with \(u=5,v=3\).

For odd primes \(p,q,r\) with \(p+2\le q,\ q+2<2p\), use \(F,S\)
from the preceding section. If \((4F)^2 a(pr)\le S(r)^2 a((2q-3)r)\),
[OddTripleEarlier](A211384OddTripleEarlier.lean) shows that a drop at
\(pqr\) forces \(Q_h(tz)<Q_h(z)\) with \(h\in\{p,q\}\), \(t\) an odd
prime different from \(h\), \(z\) an odd multiple of \(r\), and \(htz<2pqr\).
A decrease of this type need not itself be a unit step.

### Earlier decreases from small contributions at any triple

Write \(n=pqr\) for primes \(p<q\) and \(r\ge500\), and take
\(C,S(r)\) as in the simultaneous quotient test. Assume \(Q_2(n)=2\)
and that there are no primes \(x,y\), at least one odd, and \(z>1\)
with \(xyz<2n\) and \(Q_x(yz)<Q_x(z)\). Then
\[
   a(n)=M(n)>256a(n-1),\qquad C^2>128 S(r)^2.
\]
There is no assumption on \(Q_2(n-1)\).
In particular, an earlier decrease is necessary whenever
\(a(pq)/\mathrm{lcm}(a(p),a(q))\le11\).
The examples \(p\in\{2,3\},\ p<q\le23\) and \((p,q)=(5,7)\)
hold for every prime \(r\), by the small-index check.

[GrowthTripleSeeds](A211384GrowthTripleSeeds.lean) and
[GrowthTripleFloor](A211384GrowthTripleFloor.lean) propagate
\(Q_2(t)\ge512\) for \(t\ge500,\ 2t<2n\) under the same assumption
about earlier decreases. In particular, apply this at \(t=n-1\).
[GrowthTripleIntervals](A211384GrowthTripleIntervals.lean) uses
\(a(uvz)a(z)\ge a(uz)a(vz)\) for \(uvz<2n,\ z>1\) with at least one
of \(u,v\) odd. Two overlapping intervals bring the lower bound of
512 into the comparison. [GrowthTripleMain](A211384GrowthTripleMain.lean)
combines the cases, including a separate argument at \(p=2,q=5\).
This reduces the problem to a different kind of earlier decrease.
It does not prove the existence of an earlier bad index.

### Odd prime scales and the last step of a semiprime

For \(13\le p<q\) and \(r\) odd, all three primes, assume a drop
\(Q_2(pqr-1)>2=Q_2(pqr)\). A sufficient condition for an earlier
decrease **at distinct odd prime scales** is
\[
  (4C)^2 a(kr)\le S(r)^2 a((2k+1)r),\qquad
  k=\begin{cases}p& q+2<2p,\\q&2p\le q+1.\end{cases}
\]
Here \(C,S\) are as in the simultaneous quotient test.
Precisely, there are distinct odd primes \(s,t\) and an odd multiple
\(z\) of \(r\) with \(stz<2pqr\) and \(Q_s(tz)<Q_s(z)\).
[OddTripleWide](A211384OddTripleWide.lean) combines the close case
with a second interval constructed in [OddTripleWindow](A211384OddTripleWindow.lean).

Independently, assume no earlier decrease at prime scales with at
least one odd prime and product below \(N\).
[GrowthTripleProducts](A211384GrowthTripleProducts.lean) gives
\(a(xy)\ge a(x)a(y)\) for \(1<x,y,\ xy<N\), with at least one odd.
For primes \(p,q\) with \(pq<N\), [GrowthTripleSmooth](A211384GrowthTripleSmooth.lean)
gives \(Q_2(q) M(pq)\le4a(pq)\). Thus if \(q\ge500\), then
\(127a(pq)\le128a(pq-1)\). This controls the final step at a pair
index. The preceding steps can still include large jumps.

### Cancelling all three pairs in the quadratic test

For \(n=pqr\) write
\[
 S=a(p)a(q)a(r),\quad P=a(pq)a(pr)a(qr),\quad
 g=\gcd(a(p),a(q),a(r)).
\]
[TripleRatio](A211384TripleRatio.lean) proves \(M(n)S\mid Pg\) for
all primes, including repetitions. Now assume \(Q_2(n-1)>2=Q_2(n)\).
For each pair, define
\[
 E_{pq}=\frac{a(pq)}{\mathrm{lcm}(a(p),a(q))},\qquad
 d_{pq}(i)=\gcd\left(E_{pq},D(Q_2(pq),4)^i\right),
 \qquad D(x,y)=x/\gcd(x,y).
\]
Choose \(i,j,k\ge0\) independently and put
\(L=d_{pq}(i)d_{pr}(j)d_{qr}(k)\).
[TripleStrip](A211384TripleStrip.lean) recovers \(M(n)\) as the lcm of
the three terms \(a(pq)/d_{pq}(i)\), \(a(pr)/d_{pr}(j)\) and
\(a(qr)/d_{qr}(k)\). The individual singleton factors still divide the
corresponding terms. Cancelling them gives
\[
 M(n)S L\mid P g,\qquad
 L_b(p,qr) S L\mid a(pq)a(pr)g\quad\text{for every }b\ge0.
\]
Here \(L_b(p,qr)=M(n)/a(qr)\) is the earlier recovery formula.
In particular, [TripleCharge](A211384TripleCharge.lean) proves
\[
   a(pq)a(pr)g\le p^2 S L\quad\Longrightarrow\quad
   L_b(p,qr)\le p^2\ \text{for all }b,\quad\mathrm{Earlier}(2n).
\]
This works in any order. A proof that the numerical premise must
hold in at least one order is still missing.

[TripleBalance](A211384TripleBalance.lean) also proves
\(3a(n-1)S<4Pg\) and \(a(2n-1)S<4Pg\).
If \(3a(n-1)S\ge2Pg\), necessarily \(Q_2(n-1)=3\),
\(a(n)=2M(n)\) and \(M(n)S=Pg\).
At equality the three \(E\)'s are pairwise coprime,
each \(E_{pq}\) is coprime to \(D(Q_2(pq),4)\), and
\[
 \gcd(a(pr),a(qr))=\mathrm{lcm}(\gcd(a(p),a(q)),a(r)).
\]
For odd \(p,q,r\) exactly one of the three pair terms is divisible by
three. See [TripleTight](A211384TripleTight.lean),
[TripleCoprime](A211384TripleCoprime.lean) and
[TripleUnique](A211384TripleUnique.lean).

### Large earlier decreases at odd prime scales

Fix odd primes \(p<q\), an odd prime \(r\), an integer \(B\ge1\),
and a drop at \(n=pqr\). Put \(F=a(pq)/M(pq)\) and
\[
 h=\max(7,2(\lfloor\log_3(2q)\rfloor+25\,\mathbf 1_{q<560})).
\]
If \((4F)^4 B^h a(x)<a(y)\) for every \(x\ge r\) with
\((10q+1)x\le5qy\), [OddTripleQuantitative](A211384OddTripleQuantitative.lean)
forces
\[
   BQ_s(tz)< Q_s(z),\qquad stz<2n,
\]
for odd primes \(s,t\) at an odd base \(z\ge r\).
They are distinct and \(r\mid z\) except possibly when
\((p,q)=(3,q)\) with \(q\in\{5,7,11,17,19,23,29\}\)
or \((p,q)=(5,q)\) with \(q\in\{11,13,17\}\).
In those cases the alternative permits \(s=t\in\{3,5,7\}\)
and still requires \(r\mid z\), except at \((3,7)\) where it also
allows \(7r\le5z,\ 17z\le24r\).
[OddTripleAll](A211384OddTripleAll.lean) gives the unweighted version
at the ratio \(2+1/(q+1)\) in the growth test with \(B=1\).
[OddTripleGcd](A211384OddTripleGcd.lean) obtains the same decrease in
the other direction, with
\[
 B\,\frac{a(stz)}{M(stz)}
 \le B\,\frac{a(stz)}{\mathrm{lcm}(a(sz),a(tz))}
 <\gcd(Q_s(z),Q_t(z)).
\]

A separate result supplies many simultaneous inequalities. Assume
\(p\ge2^{127},\ q\ge7\cdot2^{127}\). If
\(Q_p(r)\le BQ_p(\ell r)\) for both \(\ell=5,7\), and
\[
 (4C)^2 B^4 a(5pr)<S(r)^2a((\lfloor45p/4\rfloor+1)r),
\]
then for one such \(\ell\) there are two sets of 100001 primes such
that **every ordered pair** \((s,t)\) from their product gives the
two decreases at \(z=\ell r\) and the gcd bound against the greedy
multiplier. This is [OddTripleGrid](A211384OddTripleGrid.lean).
[OddTripleBulk](A211384OddTripleBulk.lean) gives a variant with
100000 different prime choices of \(\ell\) under stronger hypotheses.

### Arbitrarily large earlier decreases for every fixed prime pair

[SuperTripleMain](A211384SuperTripleMain.lean) works directly in the
Lean 4.36.0 development with the growth theorem
[Super](A211384Super.lean). Fix any primes \(p<q\), allowing \(p=2\),
and \(B\ge1\). **For all sufficiently large primes \(r\)** a drop at
\(n=pqr\) forces primes \(u,v\), at least one odd, and \(d\) with
\[
  r\le3d,\qquad uvd<2n,\qquad BQ_u(vd)<Q_u(d).
\]
The same conclusion holds if the drop is replaced by
\(a(2n)\le G M(n)\) for any fixed \(G\). The threshold may depend on
\(p,q,B,G\). This does not bound earlier decreases or force a unit step.

Write \(t=\lceil r/3\rceil\) and \(W(i)=a(i)B^{\lfloor i/t\rfloor}\).
Without the indicated decrease, for primes \(u,v\) as above we have
\(W(ud)W(vd)\le W(uvd)W(d)\). The exponent correction works because
\(uv\ge u+v+1\). [SuperTripleProduct](A211384SuperTripleProduct.lean)
extends the inequality to arbitrary positive multipliers with at
least one odd. At the top of the interval the modulus bound yields
\[
 W(2n)W(r)\le C W(pr)W(qr),\qquad C=G a(pq) B^{8pq+4}.
\]
The overlapping intervals force \(W(jr)\le C^2W(ir)\) for
\(1\le i,\ 2i<j<2pq\), except for \(p=2,q=5\), where they give
\(W(r)\le C^4 W(t)\). Both contradict growth above the doubling scale
for large \(r\). The proof needs no prior bound on smaller bad indices.

### Comparing the triple with two earlier triples

Define the positive rational number
\[
  T(x,y,z)=\frac{a(xyz)a(x)a(y)a(z)}{a(xy)a(xz)a(yz)}.
\]
Take primes \(p<q<r\), a drop at \(n=pqr\), \(H=a(n)/M(n)\in\{1,2\}\)
and \(L\) from the simultaneous cancellation test.
For odd \(p\), [GrowthTripleGeometry](A211384GrowthTripleGeometry.lean)
constructs \(x,y,z>1\) with \(x,y\) odd,
\(x\le2p,\ 2y\le3r,\ z\le q\) and
\(xy\ge2pr,\ xz\ge pq,\ yz\ge qr,\ xyz<2n\). Then
\[
 L\,T(2,p,r)T(x,y,z)<6H g.
\]
Except when \((p,q)=(3,7)\) we also have a second triple with
\(x\le3p,\ y\le2r,\ z\le q,\ xy\ge3pr\), the same other constraints
and \(L\,T(3,p,r)T(x,y,z)<8H g\).
This follows from [GrowthTripleWeighted](A211384GrowthTripleWeighted.lean).
If both shifted triples have \(T\ge1\) and
\(2T(2,p,r),T(3,p,r)\ge\gcd(a(p),a(r))\), then
\(Q_2(\lfloor3r/2\rfloor)\le384\) outside the exceptional pair.
See [GrowthTripleDichotomy](A211384GrowthTripleDichotomy.lean).

For \(p=2\), [GrowthTripleCrossBand](A211384GrowthTripleCrossBand.lean)
requires
\[
 3L\,T(3,q,r)Q_3(q)Q_3(r)<8H Q_2(q)Q_2(r).
\]
For **every** \(3q/2\le x\le9q/5,\ 2r/3\le y<11r/15\) it also requires
\(3L T(3,x,y) Q_3(x)a(r)<8H Q_2(q)a(y)\).
These are necessary inequalities. The proofs do not give general
lower bounds for \(T\).

### First entry into doubling quotients at most three

If \(t\ge155,\ Q_2(t)\le3,\ Q_2(t-1)\ge4\), then \(t>2500000\)
and \(a(t)\le3M(t)\). Before any bad index below \(2t\), whenever
\(t=pm\) with \(p\) prime and \(m\ge600\),
[EvenTripleThree](A211384EvenTripleThree.lean) gives
\((2p)^2<3Q_p(m)\) and \((2p)^2a(m)<9M(t)\).
At the first such entry, if \(t=2q\) with \(q\) prime, then
\(q>2^{128}\), \(q\equiv11\bmod12\), \(Q_2(q)=9\),
\(Q_2(2q-1)=4\) and \(a(4q)=27a(q)\) by
[EvenTripleTwice](A211384EvenTripleTwice.lean).

At a drop at \(2pq\) with \(p,q\) prime, assume no bad index below
\(4pq\). If \(3\le p\le37\), then \(Q_2(2q)\ge4\) or the first entry
is strictly before \(2q\). This uses [EvenTripleCarry](A211384EvenTripleCarry.lean)
and [EvenTripleBefore](A211384EvenTripleBefore.lean).

### Prescribed decreases at even triples

For an odd prime \(p\), put \(\ell=\lceil p/3\rceil,\ t=2p-1\).
Fix \(B\ge1\). For all sufficiently large primes \(r\), a drop at
\(2pr\) requires
\[
 BQ_2(tr)<Q_2(r),\quad BQ_2(\ell r)<Q_2(r)
 \quad\text{or}\quad BQ_3(3\ell r)<Q_3(\ell r).
\]
In particular at \(6r\) only the comparisons at \(5r\) and \(3r\)
are needed. [SuperTriplePrescribed](A211384SuperTriplePrescribed.lean)
allows any \(\ell,t\) with \(p\le3\ell,\ 9\ell<4p,\ 4\ell<t<2p\).

[SuperTripleMany](A211384SuperTripleMany.lean) forces decreases at
at least \(\lfloor p/9\rfloor\) distinct earlier indices \(2kr\)
or \(9kr\). Fix any \(K\ge1\). For all sufficiently large \(p\),
then all sufficiently large \(r\), [SuperTripleSeveral](A211384SuperTripleSeveral.lean)
gives \(K\) distinct primes \(s>3\) satisfying the same alternative,
either \(s<2p,\ BQ_2(sr)<Q_2(r)\) for all of them or
\(9s<4p,\ BQ_3(3sr)<Q_3(sr)\) for all of them.

### Earlier decreases on a positive fraction of the interval

Write \(F=a(pq)/M(pq)\) and \(h=\lfloor\log_3(2q)\rfloor\).
Suppose \(p<q<r\) are primes, \(p\ge2000\), \(B\ge1\), and there
is a drop at \(pqr\). Suppose also that
\[
  (4F)^2 B^{4h} a(u)<a(v)
  \qquad (u\ge r,\ 1009u\le500v).
\]
[OddTripleDensity](A211384OddTripleDensity.lean) finds a single pair
of distinct odd primes \(s,t\), \(st\le2pq\), and a set \(Z\)
of odd bases with \(\lfloor r/404\rfloor\le4h|Z|\).
For all \(z,z'\in Z\) we have \(100r\le101z,\ 200z\le201z'\),
\(stz<2pqr,\ BQ_s(tz)<Q_s(z)\), and the symmetric and gcd bounds.
For fixed \(p,q,B\) the growth assumption holds eventually by
the above-two estimate in the separate Lean 4.36 development.

When \(p=2\), \(q\ge59\) or \(q\in\{29,31,43,47\}\),
\(r\ge40,\ b=\lfloor\log_3 q\rfloor\), use the alternative test
\((4F)^2B^{2(1+b)} a(10r)<a(\lfloor411r/20\rfloor)\).
[OddTripleThird](A211384OddTripleThird.lean) gives either
\(BQ_2(ir)<Q_2(r)\) at \(i=5\) or \(7\), or a single odd prime
\(t\ne3,\ t\le q\) and an odd set of bases with
\(\lfloor3r/40\rfloor\le b|Z|\),
\(97r\le20z,\ 97z\le100z',\ 3tz<4qr,\ BQ_3(tz)<Q_3(z)\).

### Comparing with an earlier binary decrease

For odd primes \(q<r\) assume just \(Q_2(2qr)=2\).
[GrowthTripleSevere](A211384GrowthTripleSevere.lean) yields an earlier
decrease at prime scales other than \((2,2)\), \(T(3,q,r)<1\),
\(T(3,x,y)<1\) for some odd \(4r/3\le x\le3r/2,\ 3q/4\le y<8q/9\),
or \(72Q_2(2r)<Q_2(r)\). The last inequality is excluded for
\(1000\le r\le1250000\) by [GrowthTripleBinarySeed](A211384GrowthTripleBinarySeed.lean).

### A nearby reset or a consecutive block of decreases

Fix primes \(p<q\), integers \(B\ge1,C\ge2,k\ge0\) and a sufficiently
large prime \(r\). At a drop at \(pqr\), choose \(x,y,d\) as in the
earlier decrease theorem, with \(k<d\). By
[SuperTripleLocal](A211384SuperTripleLocal.lean) we can require either

* \(BQ_x(yt)<Q_x(t)\) at every \(d-k\le t\le d\), or
* \(a(i)=M(i)>C a(i-1)\) for some \(x(d-k)<i\le xd\) or \(y(d-k)<i\le yd\).

Indeed use a larger threshold \(BC^{2k\max(x,y)}\) for the first
comparison. If the decrease fails at a smaller base \(t\) then
\(a(xd)>C^{k\max(x,y)}a(xt)\) or the corresponding inequality for
\(y\), forcing a large individual greedy step. See
[SuperTripleSpike](A211384SuperTripleSpike.lean) and
[SuperTripleBand](A211384SuperTripleBand.lean).

For \(2pr\), [SuperTripleBands](A211384SuperTripleBands.lean)
forces one of the following on a whole interval of length \(pr/14\).
\[
\begin{aligned}
 BQ_2(t)&<Q_2(r)&& (27pr/14\le t<2pr),\\
 BQ_2(s)&<Q_2(r)&& (17pr/42\le s\le20pr/42),\\
 BQ_3(3u)&<Q_3(u)&& (pr/3\le u\le17pr/42).
\end{aligned}
\]
At \(6r\), [SuperTripleSixth](A211384SuperTripleSixth.lean)
gives \(BQ_3(3r)<Q_3(r)\) or **both** \(BQ_2(5r)<Q_2(r)\)
and \(BQ_5(5s)<Q_5(s)\) for every \(2r/5\le s<12r/25\).

### An absolute bound of seven for the two prime scales

Fix **any** primes \(p<q\) and \(B\ge1\). For all sufficiently large
primes \(r\), a drop at \(n=pqr\) requires
\[
 x,y\ \text{prime},\quad x\le y,\quad 3\le y\le7,\quad
 r\le3d,\quad xyd<2n,\quad B Q_x(yd)<Q_x(d),\quad B Q_y(xd)<Q_y(d).
\]
Thus there are only **nine unordered pairs** to consider.
Except for \((p,q)=(2,5),(2,7)\) the base can be a multiple of \(r\).
[SuperTripleSeven](A211384SuperTripleSeven.lean) also covers
\(a(2n)\le G M(n)\) for any fixed \(G\). The lower cutoff for \(r\)
may depend on \(p,q,B,G\). The bound on the scales alone does not
exclude a drop.

The finite part of the proof uses [SuperTriplePlan](A211384SuperTriplePlan.lean).
Write \(W\) as in the earlier decrease theorem.
Absent these nine decreases, \(W(xd)W(yd)\le W(xyd)W(d)\)
whenever \(r\mid d,\ xyd<2n,\ x,y\) are 7-smooth and at least one is odd.
Replace \(p\) on the upper side of the cost inequality by a 7-smooth
\(A\ge p\). Comparing with two rows at \(ir,jr\) gives
\[
 W(xir)\le C W(Air),\qquad W(ujr)\le C W(Ajr).
\]
Choosing \(Aj\le xi,\ 2Ai<uj\) contradicts growth.
For \(253\le p\), take \(i=5,\ j=7,\ x=u\). The constructions in
[SuperTripleMesh](A211384SuperTripleMesh.lean) supply \(A,x\) with
\(10A<7x,\ 5x\le9p\) and suitable factors above \(q/5,q/7\).

For \(p<253\) the [finite certificates](A211384SuperTripleFinite.lean)
cover all \(q\) by scaling the second prime's comparisons by three.
Eleven exceptional pairs use [products of more rows](A211384SuperTripleChartMain.lean).
The last two pairs use auxiliary bases in
[SuperTripleTiny](A211384SuperTripleTiny.lean).

### Two simultaneous binary decreases or a dense set of bases

For odd primes \(q<r\) with \(Q_2(2qr)=2\),
[GrowthTripleBoth](A211384GrowthTripleBoth.lean) gives an earlier
prime-scale decrease other than \((2,2)\), or \(T(3,x,y)<1\) for
odd \(x,y>1,\ 3xy<4qr\), or all four inequalities
\[
 2qr>3125000000000,\quad q>1250000,\quad
 72 Q_2(2q)<Q_2(q),\quad 72 Q_2(2r)<Q_2(r).
\]

The following two results instead assume a drop at \(2qr\),
\(5\le q<r,\ 992\le r,\ B\ge1\). Set \(F=a(2q)/M(2q)\)
and \(h=\lfloor\log_3(2q)\rfloor\).

* For \(q\ge43\), [OddTripleBinaryDensity](A211384OddTripleBinaryDensity.lean)
  uses \((4F)^5 B^{5h+7}a(2r)<a(\lfloor65r/16\rfloor)\). Set \(L=5h+6\).
* For \(5\le q<43\), [OddTripleSmallDensity](A211384OddTripleSmallDensity.lean)
  uses \((4F)^6 B^{15}a(i)<a(j)\) whenever \(r\le3i,\ 2849i\le1424j\).
  Set \(L=15\).

In each case there is one pair \(s,t\) of primes with \(s=2\) or \(3\),
\(t\) odd and \(t\le2q+1\), and a set of bases \(Z\) with
\(\lfloor r/992\rfloor\le L|Z|\). For every \(z,z'\in Z\),
\(13r\le32z,\ 31z\le32z',\ stz<4qr,\ BQ_s(tz)<Q_s(z)\)
and the symmetric and gcd bounds hold.

### Uniform alternatives for all squarefree triples

Set \(n=pqr,\ p<q<r\) prime and \(J=\lceil M(n)S/P\rceil\), with
\(S=a(p)a(q)a(r),\ P=a(pq)a(pr)a(qr)\) as above. Fix **any**
positive integers \(B,C\). For all sufficiently large \(r\), **uniformly
in both smaller primes**, a drop at \(n\) forces at least one of the following.

1. There are primes \(x,y\le7\), at least one odd, with \(r\le3d\),
   \(xyd<2n\) and \(B Q_x(yd)<Q_x(d)\) for some \(d\).
2. There are \(x,y,z>1\) with \(x,y\) odd, \(r\le2y,\ xyz<2n\) and
   \(B T(x,y,z)<1\).
3. \(p\) is odd, \(C<J\le\gcd(a(p),a(q),a(r))\) and
   \(CB T(k,p,r)<J\) for \(k=2\) or \(3\).

See [SuperTripleAllUniform](A211384SuperTripleAllUniform.lean),
theorem `all_drop`. In particular the third case is unnecessary
for any bounded smallest prime. These alternatives also follow from
\(a(2n)\le G M(n)\) for any fixed \(G\), with a cutoff depending on
\(G,B,C\). No bound on the size of earlier decreases is proved here.

For odd \(p\), [SuperTripleUniform](A211384SuperTripleUniform.lean)
uses two shifted triples. Unless one of the required estimates fails,
\(a(3r)\le12(CB)^4G^2a(\lfloor36r/25\rfloor)\), contradicting
growth at scale \(25/12\). The pair \((3,7)\) is handled separately
by the earlier result with fixed small primes.

For \(p=2\), [SuperTripleChainBound](A211384SuperTripleChainBound.lean)
chooses an odd \(s\) with \(3r/4\le s,\ 2s+1<2r\) prime.
For any odd \(t\in[q/3,3q/8]\) the estimates at \((2,t,r),(2,q,s)\)
and \((2,q,2s+1)\) together with the scale pair \((3,3)\) at \(tr\)
would force \(Q_2(t)\le54 B^4G^2\). Two choices of \(t\) contradict
growth above two for large \(q\). The remaining finite set of middle
primes uses [SuperTripleSeven](A211384SuperTripleSeven.lean).

### Intervals and power bounds for even triples

At a drop at \(2qr\), for sufficiently large prime \(q\) and then
sufficiently large prime \(r\) (depending on \(q,B\)), the following hold.

* [SuperTripleContinuous](A211384SuperTripleContinuous.lean) gives
  primes \(x\le5,\ y\ge3\) and an interval of length \(r/100\)
  starting at or above \(67r/100\) throughout which every integer \(d\)
  satisfies \(xyd<4qr,\ BQ_x(yd)<Q_x(d)\).
* For \(B\ge1\), [SuperTripleNarrow](A211384SuperTripleNarrow.lean)
  gives a prime \(x\le5\) and an interval with the same size constraints.
  For **every** subset \(S\) of its integer points there are
  \(y\in\{3,5\},\ z=3^i5^j,\ yz\le3q\) and \(U\subseteq S\)
  with \(|S|\le\lfloor\log_3(3q)\rfloor |U|\) such that
  \(xyzd<4qr,\ BQ_x(yzd)<Q_x(zd)\) for all \(d\in U\).

The following test has **no lower threshold for \(r\)**.
For each fixed integer \(K>0\) and sufficiently large prime \(q\),
[SuperTripleRatio](A211384SuperTripleRatio.lean) gives
\[
 Q_2(r)^2\le64 B^7 Q_2(q)^3
\]
or one of two families. Either for one \(y\in\{3,5\}\) there are \(K\)
distinct prime bases \(d\ge qr/5\) with \(3yd<4qr,\ BQ_3(yd)<Q_3(d)\),
or there are \(K\) distinct primes \(u>3,\ q/5\le u<2q\) with
\(BQ_2(ur)<Q_2(r)\). The cutoff is independent of \(B\).

### The even case with explicit constants

Suppose \(q<r\) are odd primes with \(Q_2(2qr)=2\).
[GrowthTripleTwinLoss](A211384GrowthTripleTwinLoss.lean) gives an
earlier prime-scale decrease other than \((2,2)\) or
\(3T(2,x,y)<1\) for odd \(x,y>1,\ 2xy<4qr\). In the absence
of the earlier decrease one can take \((x,y)\) from
\((t,q),(r,s),(r,2s+1)\) with \(r/3\le t\le7r/20\),
\(7q/10\le s,\ 2s+1<2q\). This explicit alternative needs
neither a growth hypothesis nor an assumption on \(Q_2(2qr-1)\).

### Four earlier comparisons on the powers of three and five

For \(u,v,w\in\{3,5\}\) and \(d=3^i5^j\), test
\[
  a(uvd)a(uwd)a(vwd)a(d)
    \le a(uvwd)a(ud)a(vd)a(wd).
\]
Up to permutation there are four tests. Fix any \(D,C\ge1\).
For all sufficiently large primes \(p\), and primes \(p\le q\le r\),
at a drop at \(n=pqr\) either some test fails with \(d\ge D,\ uvwd<2n\)
or **both** of the following hold.

* \(C<\lceil M(n)S/P\rceil\le\gcd(a(p),a(q),a(r))\).
* With an absolute \(T\), for every \(A\ge1,H\ge T\) satisfying
  \((3A+1)(4H+10)+H\le\lfloor\log_3 p\rfloor\), set
  \(k=\lfloor\log_3 q\rfloor-H\). Then
  \[
   Q_3(3^{2k})^A\le Q_3(3^k)^{3A+1}.
  \]

[GridFour](A211384SuperTripleGridFour.lean) sums third differences of
\(\log a\) in the two prime directions. Finitely many initial failures
contribute only a constant. [GridInterval](A211384SuperTripleGridInterval.lean)
uses the resulting convexity of the tripling quotients in logarithms.
The second conclusion constrains just the middle prime once \(A,H\)
are fixed. Neither the four tests nor the opposite growth inequality
has been proved eventually.

### A comparison at distinct odd primes above an odd base

Suppose \(3\le q<r\) are primes and \(Q_2(2qr)=2\).
[GrowthTripleAnchorDescent](A211384GrowthTripleAnchorDescent.lean)
shows there is an earlier prime-scale decrease other than \((2,2)\),
or \(q\ge46\) and distinct odd primes \(x,y\), \(y\ge q\), with
some odd \(d>1\) satisfying
\[
 2xyd<4qr,\qquad Q_2(xyd)Q_2(d)<Q_2(xd)Q_2(yd).
\]
The comparison involves four doubling quotients. Its failure
does not itself give a bad index.

### The exact binary factor and the denominators of earlier ratios

Write \(U(x,y)=\gcd(Q_2(x),Q_y(x)),\ V(x,y)=Q_2(x)/U(x,y)\).
Set
\[
 J(x,y)=\operatorname{lcm}(V(x,y),V(y,x)),\quad
 D(x,y)=U(x,y)U(y,x)\gcd(V(x,y),V(y,x)).
\]
Here \(J\) has two arguments and denotes the recovered factor at 2.
Thus \(JD=Q_2(x)Q_2(y)\). At primes \(x,y\),
[SuperTripleReduced](A211384SuperTripleReduced.lean) gives
\(M(2xy)=J(x,y)a(xy)\).
At a drop at \(2qr\), the power test improves to
\(Q_2(r)^5\le B^7(4J(q,r))^3\) with the same alternatives as before.

Fix \(K,L,N\ge1\) and set \(B=\max(N,(L!)^3)\lfloor\sqrt{D(q,r)}\rfloor\).
For all sufficiently large primes \(q\), all primes \(r\ge q\) and
a drop at \(2qr\), one family below has at least \(K\) distinct members.

* Primes \(t\in[q/3,3q/8]\) with \(B Q_3(3tr)<Q_3(tr)\).
* Primes \(t\in[q/3,3q/8]\) with \(B T(2,t,r)<1\).
* Odd \(s\in[3r/4,r)\) with no divisor in \([2,L]\),
  \(2s+1\) prime and \(B T(2,q,s)<1\).
* Primes \(u\in[3r/2,2r)\) with \(B T(2,q,u)<1\).

In the first case the reduced denominator of \(Q_3(3tr)/Q_3(tr)\)
has a prime power divisor above \(L\). In the other cases
\(3B\,a(2xy)/M(2xy)<D(x,y)\), and one common choice of factor
in the displayed three-factor product for \(D(x,y)\) shares a prime
power above \(L\) with the reduced denominator of \(T(2,x,y)\) at
each witness. The prime powers may vary. See
[SuperTriplePowerRows](A211384SuperTriplePowerRows.lean).

### Coprime divisors in every recovered quotient

Write \(D(x,y)=x/\gcd(x,y)\). Suppose \(n=pm\ge3\), \(p\) prime,
\(a(n)=R M(n)\) and \(Q_k(n)=V\), \(k>0\).
For the general recovery formula \(L=M(n)/a(m)\), at **every**
exponent used to recover \(L\), [TripleSplit](A211384TripleSplit.lean)
gives an integer \(b\) such that
\[
 L=D(Q_k(m),VR)b,\qquad Q_p(km)=D(VR,Q_k(m))b.
\]
Suppose now \(Q_2(n)=2\) and there is no earlier prime-scale decrease
other than \((2,2)\) strictly below \(2n\), at bases greater than one.
For \(p>2,\ m\ge500\) we have \(R=1\), and at \(k=2\),
\[
  D(Q_2(m),2)\ge256,\qquad p^2<b,\qquad (p+1)^9<39366b .
\]
See [TripleSplitLarge](A211384TripleSplitLarge.lean). The exponent
comes from iterating the doubling floor of \(512\) strictly below \(2n\).

For \(n=pqr\), let \(L_p=M(n)/a(qr)\) and similarly for \(q,r\).
[TripleSplitGcd](A211384TripleSplitGcd.lean) proves at any drop that
\[
 \gcd(L_p,L_q)=C_{pq}
 =D(a(pq),\mathrm{lcm}(a(pr),a(qr))).
\]
The three \(C\)'s are pairwise coprime. Under the same absence of
earlier decreases, for **every ordering** with \(p<q\),
\[
 128\,\gcd(Q_p(r),Q_q(r))^2<C_{pq}^2,\qquad C_{pq}\ge12.
\]
[TripleSplitWindows](A211384TripleSplitWindows.lean) uses overlapping
intervals at \(5k\) and \(7k\) for a suitably chosen odd \(k\).
[TripleSplitUniform](A211384TripleSplitUniform.lean) removes the
previous cutoff \(r\ge500\). For distinct primes, each recovered
quotient therefore has two coprime divisors at least 12 and cannot be
a prime power. See [TripleSplitPrime](A211384TripleSplitPrime.lean).
An earlier decrease has yet to be converted into a bad index.

### A uniform sign test with repeated prime three or five

Let \(f_b(j)=\log a(b^j)\) and let \(\Delta\) be forward difference.
For every fixed \(D\ge1\) and all sufficiently large primes \(p\le q\le r\),
a drop at \(n=pqr\) forces at least one of these earlier inequalities.

* For \(x=3\) or \(5\), a prime \(y\), and \(d\ge D\) with \(x^2yd<2n\),
  \[
   Q_x(xyd)\,Q_x(d)<Q_x(yd)\,Q_x(xd).
  \]
* For \(b=3\) or \(5\) and \(j\) with \(D\le b^j,\ b^{j+4}<2n\),
  \(\Delta^4 f_b(j)<0\).

[SuperTripleGridPrime](A211384SuperTripleGridPrime.lean) proves
this for the more general \(a(2n)\le G M(n)\), for any fixed \(G>0\).
No gcd assumption is required. The cutoff is on the **smallest** prime.

The four tests on the powers of 3 and 5 suffice with the extra fourth
difference at 3 unless the \(Q_3(3^j)\) eventually form an exact
geometric progression. See [GridFive](A211384SuperTripleGridFive.lean).
Under that exception and the absence of both types of failure above,
[GridSquared](A211384SuperTripleGridSquared.lean) propagates constant
logarithmic second differences to multiples of a fixed base.
[GridPartner](A211384SuperTripleGridPartner.lean) compares powers of
the two distinct primes. [GridFinite](A211384SuperTripleGridFinite.lean)
uses finite differences to prove that the resulting power laws have
integral exponents. [GridIncompatible](A211384SuperTripleGridIncompatible.lean)
excludes the required equality of positive powers of 3 and 5.
The argument leaves open whether negative differences can occur.

### Restrictions on the possible jumps near a sixfold prime

For any fixed \(B\ge1,C\ge8\) and sufficiently large prime \(r\), at
a drop at \(6r\), [SixBoundary](A211384SuperTripleSixBoundary.lean)
strengthens the two alternatives at \(r\).

* If the first alternative is used, \(B Q_3(3r)<Q_3(r)\), and either
  the same inequality holds at \(r-1\) or there is a reset
  \(a(i)=M(i)>C a(i-1)\) at \(3r-1\) or \(3r-2\).
* In the other alternative, \(B Q_2(5r)<Q_2(r)\) with the full
  interval of losses at scale 5. Either the comparison of doubling
  quotients holds also at \(r-1\) or there is a reset at \(2r-1\)
  or one of \(5r-1,\ldots,5r-4\).

[Boundary](A211384SuperTripleBoundary.lean) bounds the endpoint
step at \(xr\) for prime \(x\) by a factor \(1+a(x)\).
[ResetFactors](A211384SuperTripleResetFactors.lean) excludes every
prime power at a reset. If \(a(K)\le C\), a reset has at least three
prime factors counted with multiplicity or is a product of two
distinct primes both greater than \(K\).

### Every pair of prime divisors at a large drop

Fix **any** integers \(B,C\ge1\). For all sufficiently large \(n\)
with \(Q_2(n-1)>2=Q_2(n)\), either there are primes \(x,y\), at least
one odd, and \(z>1\) with
\[
    xyz<2n,\qquad B Q_x(yz)<Q_x(z),
\]
or **all** of the following hold simultaneously.
Here \(L_p=M(n)/a(n/p)\) is the recovered quotient.

* A semiprime is impossible. Any two distinct prime divisors of \(n\)
  are accompanied by a third distinct prime divisor.
* In every decomposition \(n=pqd\) with \(p,q\) distinct primes,
  \[
   C\,\gcd(Q_p(d),Q_q(d))<\gcd(L_p,L_q),\qquad
   C Q_p(d)<Q_p(qd).
  \]
  There is no primality or coprimality assumption on \(d\).
* Every \(L_p\) is outside the prime powers. For **every** prime
  \(t\mid L_p\), if \(L_p\mid t^i b\) and \(b>0\), then \(b>C\).
  The base \(t\), exponent and cofactor can vary with \(n\).
* For \(n=pqr\) squarefree, \(\gcd(L_p,L_q)\) and \(\gcd(L_p,L_r)\)
  are coprime and their product divides \(L_p\), in every order.

These are [PairAll](A211384SuperTriplePairAll.lean), theorems
`simultaneous` and `triple`. The key growth statement in
[PairBase](A211384SuperTriplePairBase.lean) requires no drop.
if \(n=pqd,\ d>1\), in the absence of the indicated decrease,
\[
 C\,a(pd)a(qd)<a(2n)a(d).
\]
For large \(q\), [PairScales](A211384SuperTriplePairScales.lean)
chooses primes \(u,v\) near \(0.145q,0.21q\).
For \(1.5p\le x\le1.8p\) prime or bounded, two comparisons
would give a bounded ratio from \(pur\) to \(xvr\) with
\(10xv\ge21pu\), writing \(r=d\). This contradicts growth above
two. [PairFixed](A211384SuperTriplePairFixed.lean) handles any
remaining fixed pair. [PairRows](A211384SuperTriplePairRows.lean)
shows that the only common divisor of all \(L_p\) is one.
A proof excluding the large earlier decreases or the simultaneous
large pairwise gcds is still missing.

### Distinct prime bases in the common factors

In the same setting, fix any \(L\ge1\). At every sufficiently large
drop without the earlier decrease, \(n\) has at least three distinct
prime divisors. For **any two** primes \(x,y\), some pair of distinct
prime divisors \(p,q\) has
\[
   \gcd(L_p,L_q)>C,\qquad
   \gcd(xy,\gcd(L_p,L_q))=1.
\]
Indeed take a row missing each prime. If these coincide, take any
other row as the second. [PairSize](A211384SuperTriplePairSize.lean)
excludes the single-row case using growth above two.
[PairAvoid](A211384SuperTriplePairAvoid.lean) and
[PairPowers](A211384SuperTriplePairPowers.lean) give two consequences.

* If \(M(n)\mid x^i y^j b\) with \(b>0\), then \(b>C\).
* There are three distinct primes, each with a power greater than
  \(L\) dividing a pairwise gcd. The prime bases themselves need
  not exceed \(L\).

### Grids of earlier overlaps at twice a product of primes

Fix \(K,L,C,E\ge1\) and set \(B=\max(C,(L!)^3)D(q,r)\), where
\(D(q,r)\) is the binary factor defined by \(JD=Q_2(q)Q_2(r)\).
At a drop at \(2qr\) for sufficiently large primes \(q\le r\),
[ThirdDrop](A211384SuperTripleThirdDrop.lean) gives two possibilities.

* For both \(p=q,r\) and **every** \(2p\le d\le2.13p\),
  \(E Q_2(d)<Q_2(p)\).
* After possibly swapping \(q,r\), take all prime pairs \(x,y\)
  from one of the following two rectangles.

| \(k\) | \(x/q\) | \(y/r\) |
| --- | --- | --- |
| 1 | 0.90–0.91 | 1.42–1.43 |
| 2 | 0.67–0.68 | 0.96–0.97 |

In the second possibility put
\[
 m=3kxy,\quad A=M(m)/a(kxy),\quad U=Q_3(x)Q_3(y),\quad
 W=U/\gcd(U,A).
\]
Every pair satisfies \(B\,a(m)/M(m)<W\). All inputs to \(W\)
occur strictly before \(2qr\). There are disjoint sets of \(K\)
primes on each side giving \(K^2\) distinct indices \(m\).
Put \(H(x,y)=\gcd(Q_3(x),Q_{ky}(x))\) and \(V(x,y)=Q_3(x)/H(x,y)\).
One choice among \(H(x,y),H(y,x),\gcd(V(x,y),V(y,x))\) has gcd
with \(W\) whose cube is at least \(W\) and which has a prime
power divisor above \(L\) throughout the grid. The powers may vary.
See [ThirdPrimes](A211384SuperTripleThirdPrimes.lean).

[SixLower](A211384SuperTripleSixLower.lean) gives a grid without
the first alternative using \(k=2,\ x/q\in[0.72,0.73]\),
\(y/r\in[0.75,0.76]\), replacing \(Q_3\) by \(Q_6\) in \(U,H,V\)
and \(B\) by \(C D(q,r)\) in the bound. In this version
\(Q_2(x)\mid H(x,y)\) is automatic.

### Exact product and a uniform lower bound at three primes

Let \(p,q,r\) be primes, \(n=pqr\), and put
\[
 C_{pq}=\frac{a(pq)}{\gcd(a(pq),\operatorname{lcm}(a(pr),a(qr)))},
 \qquad F_p=\frac{\gcd(a(pq),a(pr))}{\gcd(a(pq),a(pr),a(qr))}.
\]
At a drop, for every recovery exponent, the following is an **identity**.
\[
 L_p=C_{pq}C_{pr}F_p.
\]
Thus \(C_{pq}C_{pr}F_p\le p^2\) suffices for an earlier bad index,
and the same holds in any order. [ExactProduct](A211384TripleExactProduct.lean)
uses the lcm of the two opposite rows. [ExactCoprime](A211384TripleExactCoprime.lean)
gives \(\gcd(C_{pq},L_r)=1\), so for every \(i\ge0\)
\[
 C_{pq}\mid D(E_{pq},D(Q_2(pq),4)^i),\qquad
 E_{pq}=a(pq)/\operatorname{lcm}(a(p),a(q)),\quad D(x,y)=x/\gcd(x,y).
\]
Neither identity requires equality in the earlier product bound.

Suppose \(Q_2(n)=2\) and there are **no** primes \(x,y\), at least
one odd, and \(d>1\) with \(xyd<2n,\ Q_x(yd)<Q_x(d)\).
Then for **every** \(p<q\) with arbitrary prime \(r\),
[HighUniform](A211384GrowthTripleHighUniform.lean) proves
\[
 2^{41}\gcd(Q_p(r),Q_q(r)) < C_{pq}.
\]
The same estimate holds for the gcd of the corresponding recovered
quotients. The proof uses the bounds \(Q_2(d)\ge2^{36}\) for
\(d\ge12000,\ 2d<2n\) and \(Q_3(d)\ge2^{128}\) for
\(d\ge48000,\ 3d<2n\). See [HighTri](A211384GrowthTripleHighTri.lean),
[HighFloors](A211384GrowthTripleHighFloors.lean) and the finite
certificates for the remaining intervals in [HighCert](A211384GrowthTripleHighCert.lean).
For \(p<q<r\), [HighDescent](A211384TripleHighDescent.lean) therefore
gives
\[
 L_p>2^{82}\gcd(Q_p(r),Q_q(r))\gcd(Q_p(q),Q_r(q))F_p.
\]
This is a lower bound. It shows why a proof by direct quadratic
comparison must also control earlier decreases or rule out drops
in the branch with no such decrease.

[HighBand](A211384TripleHighBand.lean) excludes the following
ranges by upper bounds on \(E_{pq}\) from the certified table.
The third prime can be any size.

| \(p\) | Excluded \(q\) up to |
| --- | ---: |
| 2 | 8644 |
| 3 | 4073 |
| 5 | 1204 |
| 7 | 779 |
| 11 | 267 |
| 13 | 226 |
| 17 | 159 |
| 19 | 128 |
| 23 | 105 |
| 29 | 80 |
| 31 | 73 |
| 37 | 53 |
| 41 | 46 |

[HighSize](A211384GrowthTripleHighSize.lean) gives \(pq\ge2839\).
When \(5\le p<q\), [HighBoost](A211384GrowthTripleHighBoost.lean)
replaces \(2^{41}\) by \(2^{63}\) in the pairwise inequality
using two intervals at \(4k,7k\) to cover a tripling.

### A size bound for every pair

Under the same hypotheses as the preceding section, for every
\(p<q\) we have \(pq\ge5322\), regardless of the third prime.
For \(5\le p<q<r\), the lower bound on \(L_p\) strengthens
from \(2^{82}\) to \(2^{126}\) times the same factors.
See [TripleHighWide](A211384TripleHighWide.lean), theorems
`pair_floor` and `wide_row`.

### Sharper bound on the middle prime

Under the same no-decrease assumption at \(Q_2(pqr)=2\),
[HighMiddle](A211384GrowthTripleHighMiddle.lean) proves
\(pq\ge7849\) and \(q\ge97\) whenever \(p<q\).
For \(p\ge5\), [HighWideSize](A211384GrowthTripleHighWideSize.lean)
uses the stronger \(2^{63}\) estimate, a finite certificate through
\(q=389\), and the comparison \(a(7848)\le2^{63}a(390)\) above it.
For \(p=2,3\) use the excluded ranges above.

### Six comparisons strictly between a triple and its double

For primes \(p<q<r<2p\) put \(n=pqr\). Assume \(Q_2(n)=2\).
Take \((u,v,w)\) successively equal to \((p,q,r),(p,r,q),(q,r,p)\).
At each of \((x,y,z)=(v,v,w),(u,2u,w)\), test
\[
 \gcd(a(x),a(y),a(z))\,a(xy)a(xz)a(yz)
 \le 32a(xyz)a(x)a(y)a(z).
\]
[MidChain](A211384MidChain.lean) proves that if these six inequalities
hold, there are primes \(i,j\), at least one odd, and \(d>1\)
with \(ijd<2n\) and \(Q_i(jd)<Q_i(d)\).

Indeed \(n<v^2w,2u^2w<2n\), and both shifted gcds contain the
original gcd. Without the earlier decrease, \(a(n)=M(n)\) and
\(Q_w(2u)\ge Q_w(u)\). [MidShare](A211384MidShare.lean) then gives
\(a(v^2)a(2u^2)<64^2a(uv)^2\). Both left factors exceed \(a(uv)\).
Combining the estimates along
\(q^2\ge pq,\ 2p^2\ge pr,\ r^2\ge qr\) gives
\(Q_2(q^2)<64^6=2^{36}\), contradicting the earlier doubling bound.
This leaves the case of a failed test and the problem of converting
an earlier decrease to a unit step.

### A lower bound for the largest recovered quotient

For each fixed \(k\), at every sufficiently large drop
\(Q_2(n-1)>2=Q_2(n)\), **every** prime \(s\mid n\) with
\(2n\le 7s^3\) satisfies
\[
 n^k < L_s,\qquad a(2n)<(4L_s)^5,\qquad L_s=M(n)/a(n/s).
\]
This applies to the largest prime \(r\) of every \(n=pqr,\ p\le q\le r\).
When \(2qr\le7p^2\) it applies to all three. See
[PlateauRows](A211384SuperTriplePlateauRows.lean). No earlier
quotient inequalities are assumed.

For an odd prime \(t\), put \(A=a(t^2), U=A-a(t^2-1)\) and
\(D=a(t^2(t+1))\). Two common multiples \(t^2(t+1),t(t^2-1)\)
of \(t(t+1)\) give \(A^3<UD^2\). Since \(U\le a(t)\) by greedy
rounding and \(a(t)^2\le A\), this gives \(A^5<D^4\).
See [PlateauBridge](A211384SuperTriplePlateauBridge.lean) and
[PlateauCube](A211384SuperTriplePlateauCube.lean).
[PlateauRegion](A211384SuperTriplePlateauRegion.lean) then chooses \(t\)
to give \(a(x)^5<a(2n)^4\) for \(2x^3\le7n^2\) and large \(n\).

[PlateauSize](A211384SuperTriplePlateauSize.lean) gives another
restriction. For \(E>0,\ q\le r,\ a(2n)\le G M(n),\ G\le a(r)\),
either \(a(2n)^E\le a(qr)^{E+1}\) or every block
\([x,h^{2E(E+1)}x]\subseteq[pr,2n]\), with integral \(h\ge1\),
contains a step \(d=h^i x,\ i<2E(E+1)\), with
\(a(hd)^E\le a(d)^{E+1}\).

### Uniform growth on every fixed power scale

[WalkGrowth](A211384SuperTripleWalkGrowth.lean) proves that for every
integer \(D>0\) there is an integer \(E>0\) such that for all sufficiently
large \(y\) and **all** \(x\),
\[
 x^{D+1}\le y^D \ \Longrightarrow\ a(x)^{E+1}<a(y)^E.
\]
In particular, at a drop at \(n\), every prime \(t\mid n\) with
\(n\le t^{D+1}\) satisfies \(a(2n)<(4L_t)^{E+1}\) and \(n^b<L_t\)
for each fixed \(b\), once \(n\) is sufficiently large in terms of \(D,b\).
For \(p\le q\le r\) and \(n=pqr\le p^{D+1}\) this covers all three rows.
The estimate does not give the same growth on a fixed ratio interval
such as \([n,2n]\).

* [Walk](A211384SuperTripleWalk.lean) links \(u\) to \(v\) when both
  divide a common positive index at most \(H\). For every \(A\),
  \(\gcd(a(u),A)a(v)\le\gcd(a(v),A)a(H)\).
  A chain of \(m\) links from \(z\) to \(z-1\) staying above or at \(z-1\)
  gives \(a(z)a(z-1)^m\le (a(z)-a(z-1))a(H)^m\).
* Put \(z=t^k\) with \(t\) prime and \(k\ge2\) fixed.
  [WalkCyclotomic](A211384SuperTripleWalkCyclotomic.lean) factors \(z-1\)
  into the values \(\Phi_d(t)\) for \(d\mid k\), each at most
  \(t^{\varphi(k)+1}\) for large \(t\). [WalkFactors](A211384SuperTripleWalkFactors.lean)
  inserts one factor at a time, retaining just enough powers of \(t\)
  to stay in \([z,tz)\), then removes the remaining powers.
  Thus \(m\le k+1\) and \(H=t^{k+\varphi(k)+2}\) suffice.
* Greedy rounding gives \(a(z)-a(z-1)\le a(t^{k-1})\) and
  \(a(z)\le2a(z-1)\). Since \(2a(H)\le a(tH)\),
  [WalkTransfer](A211384SuperTripleWalkTransfer.lean) yields
  \(a(t^k)^{k+3}\le a(t^{k-1})a(t^{k+\varphi(k)+3})^{k+2}\).
* [WalkTotient](A211384SuperTripleWalkTotient.lean) uses the divergent
  sum of reciprocal primes to choose \(k\) with \(5D(\varphi(k)+3)<k\).
  [PlateauLayer](A211384SuperTriplePlateauLayer.lean) and
  [PlateauGrid](A211384SuperTriplePlateauGrid.lean) start with the
  square-to-cube estimate and iterate the preceding inequality at
  primes between \(m^j\) and \(2m^j\) for \(2k<j\le3k\).
  The resulting estimate interpolates to every sufficiently large \(y\).
  [PlateauLarge](A211384SuperTriplePlateauLarge.lean) applies it to the
  prime divisors at a drop.

### A comparison at each pair and a relative bound for odd triples

Suppose \(Q_2(pqr)=2\), with \(p<q\) and arbitrary prime \(r\).
Assume no earlier decrease at prime scales with at least one odd
and base greater than one below \(2pqr\).
For \(x=pq-1,2pq-2,2pq-1\), [MidPeak](A211384MidPeak.lean) proves
\[
 7\cdot2^{28} Q_r(x)< Q_r(pq).
\]
Indeed \(q\ge97,\ pq\ge7849\), so \(7a(pq)\le8a(pq-1)\) by
greedy rounding. The earlier doubling bounds at \(pq-1\) and \(pqr-1\)
then give the three comparisons.

For \(3\le p<q<r\) under the same assumptions, put
\(C=37837\) if \(r\ge8000\), \(C=3\) if \(334\le r<8000\), and \(C=1\)
otherwise. [Jump17Ratio](A211384Jump17Ratio.lean) gives a choice of
\(k=2,3\) and a shifted triple \(x,y,z\) in the window described above
with \(kpr<pqr,\ xyz<2pqr\) and
\[
 C\,T(k,p,r)\,T(x,y,z)<T(p,q,r).
\]
[Jump17](A211384Jump17.lean) keeps the original ratio in this inequality.
Thus if \(T(x,y,z)\ge1\), the ratio already fell below
\(T(p,q,r)/C\) at the smaller product \(kpr\).

### Simultaneous quotient falls inside a short interval

Suppose \(n\ge7\) and \(Q_2(n)=2\). Write \((p,L,H;b,c)\) for the
following assertion for **every** integer \(t\) with \(Ln\le1000t\le Hn\).
\[
 n\le pbt<pct<2n,\qquad Q_p(ct)<Q_p(bt).
\]
Then at least one of \((11,23,24;4,7),(7,36,39;4,7),(5,55,57;4,7)\)
holds. In the absence of an earlier Bad, one can instead take \(b=2,c=3\)
and one of \((p,L,H)=(13,40,44),(11,58,60),(7,82,84),(5,120,122)\).
In the absence of Decrease below \(2n\), one of the last three bands
even gives \(2^{41}Q_p(3t)<Q_p(2t)\). These follow by chaining the
bounds on \(a(ct)/a(bt)\) that a failed band would give.

There is also a common starting index. Take the least \(m\ge8\) with
\(a(2m-2)<2a(m)\). Then \(2500000<m\le n\),
\(3a(m-1)<2a(m)\), and either \(a(m)=M(m)\) or both \(a(m)=2M(m)\)
and \(Q_2(m-1)=3\). For **every** integer \(p\ge2\) with \(7p<m\),
put \(x=\lceil m/p\rceil\). Minimality gives \(Q_p(2x-2)<Q_p(x)\).
At some \(x<d\le2x-2\) with \(m<pd\le2m-2\), we therefore have
\[
 Q_p(d)<Q_p(d-1),\qquad
 a(d-1)<Q_p(d)(a(d)-a(d-1))\le Q_p(d)M(d).
\]
The base indices in these comparisons need not divide one another.
The conclusions alone do not produce an earlier Bad or Decrease.

### Third differences supported on small odd primes

Set \(T(x,y,z)=a(xyz)a(x)a(y)a(z)/(a(xy)a(xz)a(yz))\).
For primes \(18238\le p<q<r\) with \(Q_2(pqr)=2\), at least one holds.

* There is a Decrease below \(2pqr\).
* Some distinct odd primes \(x,y,z\le127\) and positive \(d\), with
  all prime factors of \(d\) odd and at most 127, satisfy \(xyzd<2pqr\) and
  \[
  a(xyzd)a(xd)a(yd)a(zd)<a(xyd)a(xzd)a(yzd)a(d).
  \]
* Either \(T(2,p,r)<1\) or \(T(3,p,r)<1\).
* \(37837<T(p,q,r)\le\gcd(a(p),a(q),a(r))\).

The three lists of allowed primes for \(x,y,z\) are disjoint, given by
the factors of the three supports in MidGrid. Summing the mixed
differences over products of these primes compares two interior boxes
with the original triple. In fact, with no such negative third difference,
whenever \(48C^2\le Q_2(\lfloor3r/2\rfloor)\), at least one of
\(C T(2,p,r),C T(3,p,r)\) is strictly below \(T(p,q,r)\).
This relative comparison does not assume absence of Decrease.

### An exponent strictly above five quarters

There are fixed positive integers \(A,B\) with \(5B<4A\) such that for
every sufficiently large \(n\) and **every** \(m^3\le n^2\),
\[
 a(m)^A<a(2n)^B.
\]
See [MoreGrowth](A211384SuperTriplePlateauMoreGrowth.lean).

The main input is a shifted prime. For all large \(m\), there are primes
\(m<p\le6m/5+1\) and \(d\mid p-1\) with \(d^4\le m\le d^D\)
for an absolute \(D>0\). [MoreSieve](A211384SuperTriplePlateauMoreSieve.lean)
ports the uniform sieve through A211384Strong.cross_count to Lean 4.36.
[MoreShift](A211384SuperTriplePlateauMoreShift.lean) applies it to primes
in a range with a large sum of reciprocals.

Take a prime \(t\) just above \(\sqrt m\), round \(t\) up to a multiple
\(z\) of \(d\), and put \(u=(p-1)z/d,\ y=\min(2n,2m^2)\).
Then \(pz,t^2(t+1)\le y\). The terms \(a(p),a(p-1)\) are coprime,
so their two gcds with \(a(z)\) have product at most \(a(z)\).
[MoreBasic](A211384SuperTriplePlateauMoreBasic.lean) gives
\(a(m)^2a(z)\le a(y)a(u)\). The prime square estimate gives
\(a(m)^3<a(z)a(y)^2\), hence \(a(m)^5<a(y)^3a(u)\).
[MorePower](A211384SuperTriplePlateauMorePower.lean) ensures
\(u^{3D+1}\le y^{3D}\), so the power scale theorem absorbs the last
factor with a strict saving in the exponent.

### The quadratic test at large drops

For each fixed \(k\), at every sufficiently large drop \(n\),
**all** prime divisors \(p\mid n\) satisfy \(p^k<L_p\).
This applies without constraints on the factorization or on earlier
decreases. In particular the sufficient test \(L_p\le p^2\) fails
at any large drop. Proving it for a first counterexample would require
an additional argument specific to counterexamples.

[MoreBasic](A211384SuperTriplePlateauMoreBasic.lean) uses a prime
\(x<t\le2x\) and the coprime pair \(a(t),a(t-1)\).
Comparison at \(ty,(t-1)y\) gives
\(a(x)^2a(y)<a(2xy)^2\) for every sufficiently large \(x\)
and every positive \(y\). Thus for fixed \(C,k\), eventually in \(y\)
and **uniformly** for all positive \(x\), \(Cy^k a(x)<a(2xy)\).
Take \(x=n/p,\ y=p,\ C=4\), and use growth above a factor of
two for each of the finitely many small primes separately.

The shifted prime sieve yields three stronger estimates.

* [MoreAny](A211384SuperTriplePlateauMoreAny.lean) gives an absolute
  \(D>0\) such that for large \(p\) with \(p^2\le n\),
  \(p\,a(p)^D\le(4L_p)^{2D}\).
* [MoreReserve](A211384SuperTriplePlateauMoreReserve.lean) gives for
  every fixed \(R>0\) some \(J>0\) such that
  \(a(2n)a(p)^J<L_p^{2J}\) if \(n\le\min(p,n/p)^{R+1}\)
  and \(n\) is sufficiently large.
* [MoreRows](A211384SuperTriplePlateauMoreRows.lean) gives fixed
  positive \(J,K\) with \(K<5J\) and \(a(2n)^J<L_p^K\)
  whenever \(n\le p^3\) and \(n\) is sufficiently large. This covers
  the largest prime of every large triple.

### What happens two steps short of the double

Take the least \(m\ge8\) with \(a(2m-2)<2a(m)\) as above. In the
absence of a Bad below \(2m\), every \(m=pq\) with \(p\)
prime and \(q\ge601\) satisfies \((2p)^2 a(q-1)<2a(m)\). For primes
\(p\le q\) this forces \(p\ge59\), or \(p\ge79\) if \(a(m)=M(m)\).

In the absence of Decrease below \(2m\),
[Jump17Three](A211384Jump17Three.lean) gives **at least three
distinct prime factors** of \(m\), and \(a(m)=M(m)>2^{35}a(m-1)\).
In fact for any \(m=pqd>2500000\) with \(p<q\) prime and \(d>1\),
the absence of Decrease below \(2m\) gives
\[
 511a(pd)a(qd)<a(2m-2)a(d).
\]
Outside \((p,q)=(2,5)\) the factor can be raised to 262143.
This bound uses neither minimality nor an assumption on \(Q_2(m)\).
Every intermediate multiple of \(d\) below \(2m\) is at most \(2m-2\).

For \(Q_2(n)=2\) with no Decrease below \(2n\), fix a block
\(5\le p\le q,\ 2q\le3p,\ q^2\le n,\ 12000q<n\).
For all but at most one integer \(s\in[p,q]\), set \(x=\lceil n/s\rceil\).
Then \(2^{17}Q_s(2x-2)<Q_s(x)\). Indeed, if \(x<y\le2x-2\)
and \(Q_2(y-1)\ge K^2\), then \(a(2i-2)<K a(i)\) cannot hold
at both \(i=x,y\). See [Jump17Most](A211384Jump17Most.lean).

### An effective exponent of 83/37 at every factor

If \(1\le m\le n\) and there is no Bad below \(n\), then
\[
 n^{83}a(m)^{37}\le(2m)^{83}a(n)^{37}
\]
provided \(m\ge600\) or \(n\ge1664100\).
[MidAPSample](A211384MidAPSample.lean) certifies a steady prime
\(t\equiv2\bmod3\) in the shorter interval obtained with
\(10dm\le9n,\ a(n)\le H a(m),\ dH\le100000,\ m\ge2^{127}\).
The certificate checks both denominator grids with kernel reduction.
[MidRatio](A211384MidRatio.lean) then gives a factor exceeding six
at scale \(20/9\) before the first Bad, and
[MidPower](A211384MidPower.lean) iterates the estimate.
In particular \(36a(m)<a(5m-1)\) for \(m\ge200\) and
\(216a(m)<a(11m-1)\) for \(m\ge600\), with no Bad below the endpoint.
This excludes \(M(25q)\ge a(25q-1)\) for primes \(q\ge40\) in that range.
If the first Bad is at \(25q+1\) and its value is divisible by six,
then \(4a(25q)<5a(25q-1)\).

For a drop at \(n=pm\), \(p\) prime, with no Bad below \(2n\),
[MidRows](A211384MidRows.lean) and [MidLift](A211384MidLift.lean) give
\[
 p^{83}\le (4L_p)^{37},\qquad
 p^{83}Q_2(m)^{37}\le2^{83}(4L_p)^{37}.
\]
For \(p=5,11\) one also has \(9Q_2(m)<L_5\) and \(54Q_2(m)<L_{11}\)
respectively. At \(n=pqr\) the first bound gives descent whenever
\((4C_{pq}C_{pr}F_p)^{37}<p^{83}\). This improves on the quadratic
test for \(p\ge299\), with an explicit threshold and no size cutoff
on the other two primes.

### One greedy step shared by almost all prescribed multipliers

Assume only \(Q_2(n)=2\). Fix any integer \(K>0\).
[InteriorAlmost](A211384SuperTripleInteriorAlmost.lean) proves the
following for **every** sufficiently large \(x\) with \(100x\le n\).
Put \(y=\lfloor n/x\rfloor+1\). Choose one of the intervals
\[
 [1.05y,1.0505y],\qquad [0.64y,0.6405y].
\]
In at least one interval, for **every nonempty finite set** \(S\) of
integer multipliers in the interval, there is a single composite
\(x<d\le3x\) with
\[
 d^2<\Delta a(d),\qquad K a(d)<d\Delta a(d),\qquad
 \left\lfloor a(d-1)/M(d)\right\rfloor+1\le\lfloor d/K\rfloor.
\]
Outside a subset of \(S\) of cardinality strictly less than \(|S|/K\),
**all** its members \(p\) satisfy
\[
 n<p(d-1)<pd<2n,\qquad Q_p(d)<Q_p(d-1),\qquad
 Q_p(d)^2 a(d)<Q_p(d-1)^2a(d-1).
\]
In particular a set of at most \(K\) multipliers has no exceptions.
The threshold on \(x\) depends only on \(K\). The assertion needs no
primality, factorization, or hypothesis about earlier decreases.

For the proof write \(f(d)=\log a(d)\). The log gain from
\(\lfloor1.1x\rfloor\) to \(\lfloor2.9x\rfloor\) is arbitrarily large,
so one of the two pieces split at \(\lfloor1.7x\rfloor\) has large
gain. Each exceptional multiplier pays at least half of
\(f(d)-f(d-1)\) in its own log gain. Its total cost throughout the
piece cannot exceed \(\log 2\). Summing over \(S\) leaves a step with
both few exceptions and a large relative increment. The greedy
recurrence bounds that increment by \(M(d)\).

[InteriorMass](A211384SuperTripleInteriorMass.lean) also gives a
lower bound on the **sum** of the increments where the quotients
for every member of \(S\) fall. If \(n<pb,\ pc<2n\) throughout \(S\)
and \(2^{|S|+1}a(b)<a(c)\), that sum in \((b,c]\) exceeds
\(a(c)/2^{|S|+1}\). [InteriorStep](A211384SuperTripleInteriorStep.lean)
chooses arbitrarily many distinct prime multipliers for one composite
step if \(x,n/x\) are both sufficiently large.
[InteriorBlocks](A211384SuperTripleInteriorBlocks.lean) gives arbitrary
fixed factors of decrease across two full bands of base indices.
The common fall at adjacent bases does not imply a fall along divisibility.

### Explicit gcd bounds without a restriction on the factorization

[Jump17Fifth](A211384Jump17Fifth.lean) removes the exception at
\(p=2,q=5\) in the estimate two steps short of the double. For \(d>250000\)
and no Decrease below \(20d\), put \(t=\lceil d/6\rceil\).
Then
\[
 Q_3(t)(a(2d)a(5d))^6\le(a(20d-2)a(d))^6,\qquad Q_3(t)>2^{120}.
\]
Consequently \(262143a(pd)a(qd)<a(2n-2)a(d)\) for all \(n=pqd>2500000\),
distinct primes \(p,q\), and \(d>1\) if there is no Decrease below \(2n\).
If also \(a(2n-2)<2a(n)\), [Jump17Rows](A211384Jump17Rows.lean) gives
\[
 262143\gcd(Q_p(d),Q_q(d))<2\gcd(Q_p(qd),Q_q(pd)),\qquad
 262143 Q_p(d)<2Q_p(qd).
\]
In particular, for **every** two distinct prime divisors of that \(n\),
the gcd of \(Q_p(n/p)\) and \(Q_q(n/q)\) is at least 131072.

### Product growth when one argument dominates

For every fixed \(k\), all large \(y\), and **every** \(x\ge y\),
[PlateauLift](A211384SuperTriplePlateauLift.lean) gives
\[
 y^k a(x)^2a(y)<a(2xy)^2.
\]
The shifted prime argument allows a second application of the elementary
product estimate at the smaller common multiple. In fact for an absolute
\(D>0\) and every \(0<t^D\le y\), it gives
\(a(t)a(x)^4a(y)^2<a(2xy)^4\).

### Avoiding prime powers at the simultaneous step

The step \(d\) in the preceding simultaneous fall theorem can always
be chosen with **at least two distinct prime divisors**.
[InteriorMulti](A211384SuperTripleInteriorMulti.lean) proves more generally
that the same argument can avoid any set whose total logarithmic gain
is bounded uniformly in \((b,2b]\) for \(b\ge2\).

Indeed for \(d=p^i\ge3,\ i\ge1\), the increment is at most
\(a(p^{i-1})\). Applying the uniform multiplier estimate at
\(\lfloor p/3\rfloor\) bounds this by \(C a(d-1)/p^2\) for an
absolute \(C\). Each prime contributes at most once in \((b,2b]\).
Thus the total log gain on prime powers there is at most
\(C\sum_{p\ge2}1/p^2\). See [InteriorSum](A211384SuperTripleInteriorSum.lean).
The argument does not bound the same sum for indices with two distinct
prime factors.

### Quotient decreases from an upper bound on a product

Write \(Q_p(d)=a(pd)/a(d)\). Fix \(K>0\) and suppose \(x\ge y\),
with \(y\) sufficiently large. If \(4N\ge7xy\) and \(a(N)\le a(x)a(y)\),
then \(3x>5y\), and for every prime \(y<p\le1.01y\) there are a prime
\(q\) and \(v>0\) such that
\[
 p^2qv<N,\qquad Q_p(qpv)<Q_p(pv).
\]
There are at least \(K\) choices of \(p\). [Spread](A211384SuperTriplePlateauSpread.lean)
uses \(a(p)^2\le a(p^2)\) and rounds \(x\) up to a multiple of \(p\).
For \(x/y\) sufficiently large, even \(20N\ge21xy\) suffices to
give a \(K\times K\) array of primes \(p>y,\ q>x/y\) with
\(xy<p^2q<1.05xy\) and \(Q_p(qp)<a(p)\le Q_p(p)\).
See [Inside](A211384SuperTriplePlateauInside.lean).

For fixed \(B,C,U\) and \(20N\ge21xy,\ a(N)\le C a(x)a(y)\),
[Constant](A211384SuperTriplePlateauConstant.lean) gives for every
\(3\le d\le U\) an array of the same size with \(xy<pqd<1.05xy\)
and \(B Q_p(qd)<Q_p(d)\). This uses growth from \(y\) to \(dy\).

[Block](A211384SuperTriplePlateauBlock.lean) gives **one array across
a whole interval**. For every sufficiently large \(D\) and **all**
\(k\ge1,\ x\ge y\ge(3D)^{4k},\ 20N\ge21xy\), suppose
\[
 a(N)^k a(y)\le(a(x)a(y))^k.
\]
Then at all \(K^2\) prime pairs and every \(D\le d\le1.01D\),
\(xy<pqd<1.05xy\) and
\[
 a(y)Q_p(qd)^{2k}<Q_p(d)^{2k},\qquad
 a(y)\gcd(Q_p(qd),Q_q(pd))^{2k}<\gcd(Q_p(d),Q_q(d))^{2k}.
\]
The input from [Dilation](A211384SuperTriplePlateauDilation.lean)
is \(a(d)^j<a(y)\) for large \(d\) and all \(j\ge1\)
with \((2d)^{2j}\le y\), by iterating the prime square estimate.
These statements require an upper bound on \(a(N)\) in terms of two
factors. A general drop at three primes supplies a bound using three
pair terms.

### Testing every power of a recovered quotient in the upper interval

At a drop write \(p\mid n\) prime, \(x=n/p\) and
\(L_p=M(n)/a(x)\). Fix any \(B,C,K\ge1\). For all sufficiently large
\(n,p\), [Dense](A211384SuperTriplePlateauDense.lean) proves **one**
of the following.

* For every integer \(j\ge1\), even one varying with \(n\),
  \[
  C^j a(\min(x,21p^j))<L_p^j,\qquad
  n\le21p^{j+1}\ \Longrightarrow\ C^j a(2n)<L_p^{j+1}.
  \]
* There is a \(K\times K\) array of primes \(s,t\), with
  \(1.7p<s\le1.8p\), and a single \(20\le D\le x\) such that
  for **every** pair and every integer \(D\le d\le1.05D\),
  \[
  1.7n<std<1.91n,\quad Q_s(td)\le4L_p,\quad BQ_s(td)<Q_s(d).
  \]

In particular for \(p<q<r,\ n=pqr\) one can use \(j=2\) at \(r\)
and at each other sufficiently large factor whose cube is at least
\(n/21\). [Window](A211384SuperTriplePlateauWindow.lean) bounds
the upper quotients using \(a(2n)\le4M(n)\).
[Amplify](A211384SuperTriplePlateauAmplify.lean) compares successive
arguments at ratio \(\lfloor8p/5\rfloor\).
[Geometric](A211384SuperTriplePlateauGeometric.lean) groups the
steps in threes to pay for \(C^j\) using growth above doubling.

There are further bounds that allow either alternative.

* For every fixed \(k\), all large \(p,x\) and **all** \(s\ge p,\ u\ge x\)
  with \(103su\le200n\), [Rise](A211384SuperTriplePlateauRise.lean) gives
  \[
  \min(x,p)^k a(u)^2 a(s)<(4L_p a(x))^2.
  \]
  This includes \(u=\max(x,td)\) for the array. [Close](A211384SuperTriplePlateauClose.lean)
  and [Narrow](A211384SuperTriplePlateauNarrow.lean) reduce the scale
  needed in the shifted prime estimate to \(1.03\).
* For all large \(x\) and every \(0<s\le1.8p\), every prime power
  dividing \(a(s)\) is at most \(4L_p\). For any fixed \(v>0\)
  the same bound holds for every divisor of \(a(s)\) dividing any
  power of \(a(v)\), once \(x\) is sufficiently large in terms of \(v\).
  [Support](A211384SuperTriplePlateauSupport.lean) uses a prime
  \(x<t\le1.1x\) with \(v\mid t-1\). The terms at \(t-1,t\) are coprime.
* [Exceptional](A211384SuperTriplePlateauExceptional.lean) bounds
  \(\sum 1/v\) over **all primes** \(v\le x\) violating this last
  bound for some \(s\) and some exponent, by an absolute constant.
  Indeed every prime in \((x,1.1x]\) avoids \(1\bmod v\) for all these \(v\),
  so the uniform sieve applies.

### Restricting the earlier decreases and testing products of quotients

Let \(p<q<r\) be primes with \(Q_2(n)=2,\ n=pqr\).
[Jump17Local](A211384Jump17Local.lean) and [Jump17Specific](A211384Jump17Specific.lean)
give the following alternative with **no monotonicity hypothesis on the quotients**.

1. The first \(d\ge12000\) with \(Q_2(d)<2^{36}\) satisfies
   \(2500000<d<n\) and has an odd prime divisor \(s\) with \(d/s\ge12000\).
   Or the first \(d\ge48000\) with \(Q_3(d)<2^{128}\) has
   \(1664100<d,\ 2d<n\) and a prime divisor \(s\) with \(d/s\ge48000\).
   In either case deleting \(s\) takes the quotient back above or to the threshold.
2. For \(x=p\) or \(q\), \(2Q_x(r-1)<Q_x(2)\).
   Then \(x\ne2\), and \(Q_x(2st)<Q_x(2t)\) for a prime \(s\)
   and positive \(t\) with \(2st\mid r-1\).
3. For \(x=p\) or \(q\), \(8192a(x(r-1))<a(xr-1)\).
   The sum of the \(x-1\) intervening greedy moduli exceeds
   \(8191a(x(r-1))\).
4. \(510 T(p,q,r-1)<T(p,q,r)\).

If there is no Decrease below \(2n\), [Jump17Reset](A211384Jump17Reset.lean)
also gives, outside case 3,
\[
 384 T(p,q,r-1)<T(p,q,r),\qquad24 T(p,q,2r-2)<T(p,q,r).
\]
Either \(T(p,q,2r-1)<T(p,q,r)\), or \(2r-1\) is neither a prime power
nor a semiprime and \(a(2r-1)=M(2r-1)>24a(2r-2)\).

Still assuming no Decrease below \(2n\), fix \(H=2^k\) with
\(4(2H+1)^2\le p\). For **any finite list** of pairs
\(i,t\ge2,\ 40Ht\le n\), allowing repetitions, with \(\prod i\le H\),
[MidLadderRows](A211384MidLadderRows.lean) gives
\[
 \gcd(Q_p(r),Q_q(r))^{k+1}\prod Q_i(t)<(2C_{pq})^{k+1}.
\]
This includes \(Q_2(t)^k\). At \(n=pqd\) for arbitrary \(d>1\),
the same result holds with \(r\) replaced by \(d\) and \(C_{pq}\)
by \(\gcd(Q_p(qd),Q_q(pd))\). [MidCeiling](A211384MidCeiling.lean)
bounds the rise from some \(u<n/(2H)\) to some \(v>3n/5\).
[MidLadder](A211384MidLadder.lean) fits the list into this interval
by lifting each base to an odd multiple.

### Short quotients at triples with a small first prime

Write \(n=pqr\) with primes \(p<q\le r\), \(G=\gcd(Q_p(r),Q_q(r))\)
and \(C=C_{pq}\). Assume \(Q_2(n)=2\) and no quotient decrease before
\(2n\). The following cutoffs hold even when \(q=r\).

* For \(p=2\), we have \(q>2\,500\,000\). Three overlapping intervals
  give \(G^3 Q_2(x)Q_2(y)<(2C)^3\) when \(q\ge164\), \(x,y>1\)
  and \(110x+55y\le qr\). After a preliminary bound \(q>33000\),
  use \(x=4\,849\,845,\ y=2x\). Seven divisors of \(4x\) certify
  \(Q_4(x)>2^{1911}\) by an lcm calculation. Thus \(2^{636}G<C\).
  Eight intervals suffice to exclude the remaining values of \(q\)
  through the cutoff by bounding \(a(2q)/a(q)\).
* For \(p=3\), we have \(q>1\,666\,666\). Four intervals give
  \(G^4 Q_9(x)<(2C)^4\) for \(q\ge4074,\ x>1,\ 300x\le qr\).
  At \(x=4\,934\,930\), ten divisors of \(9x\) give
  \(Q_9(x)>2^{3663}\), forcing \(2^{914}G<C\) after the initial cuts.
* For \(p\ge5\), we have \(pq>105000\). Two intervals cover
  \([u,v]\) with \(n\le5u,\ 301u\le100v,\ v<2n\) and
  \(G^2a(v)\le (2C)^2 a(u)\). For \(b=400000\) and then \(800000\),
  rounding to a multiple of a base in \([b,2b]\) transfers certified
  tripling bounds into this interval. The resulting savings are
  \(2^{209}G<C\) and \(2^{283}G<C\), respectively.

More generally, for \(q\ge140\cdot2^k\), any list of pairs
\((i,t)\) with \(i,t\ge2,\ \prod i\le2^k,\ 80\cdot2^k t\le n\)
satisfies \(G^{2k+1}\prod Q_i(t)<(2C)^{2k+1}\).
The version with the recovered quotient in place of the cost works
for arbitrary \(p\ge2,\ r>1\) without primality.

### Consecutive multiples of a prescribed factor

For every \(K>0\) there is a threshold \(T(K)\) independent of \(p\).
Suppose \(n=pm,\ p>0,\ m\ge T(K)\) and \(Q_2(n)=2\). Put
\(x=\lfloor m/(2000K)\rfloor+1\). There is a single \(x<d\le3x\)
with at least two distinct prime factors and
\[
  d^2<\Delta a(d),\qquad K a(d)<d\Delta a(d),\qquad
  \lfloor a(d-1)/M(d)\rfloor+1\le\lfloor d/K\rfloor.
\]
For one \(i\in\{1280,2100\}\), **all** \(K\) multipliers
\(s=(iK+j)p,\ 0\le j<K\), satisfy
\[
 n<s(d-1)<sd<2n,\quad Q_s(d)<Q_s(d-1),\quad
 Q_s(d)^2a(d)<Q_s(d-1)^2a(d-1).
\]
This uses the greedy recurrence and short doubling alone. These are
comparisons at adjacent bases. A decrease along a prime multiplication
requires a separate argument.

### Five successive increases for triples with a large first prime

Under the same short doubling and no-decrease assumptions,
[Odd17Big](A211384Odd17Big.lean) proves \(pq>1\,904\,000\) and
\(2^{1260}G<C\) for \(101\le p<q\le r\). Each row supplies the size
hypotheses of the next using \(q^2>pq\) and \(r\ge q\).

| Number of intervals | Multiplier | Base | Exponent \(e\) in \(2^eG<C\) | Strict lower bound on \(pq\) |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 3 | 4934930 | 468 | 260000 |
| 5 | 9 | 4934930 | 731 | 720000 |
| 7 | 33 | 4914000 | 964 | 1140000 |
| 9 | 91 | 4554000 | 1198 | 1875000 |
| 9 | 117 | 4620000 | 1260 | 1904000 |

[MidLongLinks](A211384MidLongLinks.lean) starts at denominator 2
and extends a chain by overlapping the previous left endpoint with
the next right endpoint. At denominator \(d\), the left endpoint is
\(p\lceil q/d\rceil r\). The initial right endpoint is at least
\(197n/200\). For odd \(b\) a base \(t\) can be shifted to any
multiple \(zt\) in the resulting interval with \(bzt\) below its right
endpoint. The first row separates starts below \(2t\) to avoid
losing a full extra \(t\). [MidOddRows](A211384MidOddRows.lean)
certifies the last three multipliers by lcms of terms through five
million, including \(Q_{117}(4620000)>2^{11351}\).

### A single cutoff for all squarefree triples

[Odd17All](A211384Odd17All.lean) removes the lower bound of 101
on the first prime. For **all** primes \(p<q\le r\), if \(Q_2(pqr)=2\)
and any of
\[
 pq\le1\,904\,000,\quad q\le1379,\quad pqr\le2\,627\,520\,000
\]
holds, there is a quotient decrease at prime scales below \(2pqr\).
The decrease compares \(Q_s(td)<Q_s(d)\) for primes \(s,t\), at least
one odd, with \(d>1,\ std<2pqr\). It need not give an earlier Bad.

For \(5\le p\le100\), choose an odd \(x\) with
\(9p/5\le x\le39p/20\) and restrict the denominator to \(40d\le q\).
This gives a right endpoint at least \(9n/10\) in the chain.
Each bound on \(pq\) now gives a larger lower bound on \(q\) by
\(pq\le100q\), enough to run all five comparisons with adjusted
denominators. In particular \(2^{1260}G<C\) holds throughout
\(5\le p<q\le r\) if short doubling occurs without such a decrease.
For 2 and 3 the individual bounds above suffice.

### Simultaneous losses when the doubling quotient is small

Call two deletions at \(d\) large at level \(H\) if two distinct
prime divisors \(s,t\) have \(d/s,d/t\ge H\). At a first crossing
below a fixed threshold among bases at least \(H\), both cofactors
then have quotients at or above the threshold.

* If \(12000\le m<N,\ Q_2(m)<2^{36}\), the first such crossing
  occurs at \(2500000<d<N\) with two large deletions at level 12000,
  or the first \(Q_3(d)<2^{148}\) on bases at least 60000 satisfies
  \(1664100<d,\ 2d<N\) and has a deletion leaving at least 60000.
  See [Jump17Both](A211384Jump17Both.lean).
* For \(n\ge7,\ Q_2(n)=2\), [Jump17Reduction](A211384Jump17Reduction.lean)
  gives \(a(n)=M(n)>128a(n-1)\) unless there is an earlier first
  crossing of \(2^8\) for doubling on bases at least 500, or \(2^{23}\)
  for tripling on bases at least 1000 with \(2d<n\). Each has two
  large deletions at the stated level, except possibly for tripling
  at \(d=s^e\) or \(s^e P\), with \(s\in\{2,3,5,7\}\) and \(e>0\).
  If present, \(P\ne s\) is prime and \(s^e<1000\).

Assume now there is no Bad below \(2d\). At the first \(d\ge155\)
with \(Q_2(d)<4\), [Jump17Four](A211384Jump17Four.lean) forces
two large deletions at level 8 or \(Q_2(d-1)=4,\ Q_2(d)=3\).
In the latter alternative either \(d=2q,\ Q_2(q)=9,\ q\equiv11\bmod12\),
or \(d=4q,\ Q_2(2q)=6,\ a(2q)\) is odd, for a prime \(q\).
At **every** \(d\ge8\) with \(Q_2(d-1)>2=Q_2(d)\),
[Jump17Joint](A211384Jump17Joint.lean) gives two large deletions
at level 32, and at level 81 unless \(d=32q\) or \(64q\) for a prime \(q\).

### Two prime deletions at the first quotient two

Suppose \(n\ge7,\ Q_2(n)=2\) and there is no Bad below \(2n\).
[Jump17Double](A211384Jump17Double.lean) finds the first \(d\ge7\)
with \(Q_2(d)=2\), with \(2500000<d\le n\). Two distinct primes
dividing \(d\) leave cofactors at least 32 with doubling quotient
at least three. At least one prime is odd. Moreover either

* both cofactors can be chosen with doubling quotient at least four
  and \(a(d)=M(d)>2a(d-1)\), or
* the first \(m\ge8\) with \(Q_2(m)<4\) satisfies
  \(2500000<m<d,\ Q_2(m)=3\). Two prime deletions from \(m\)
  leave cofactors at least 8 with doubling quotients at least four,
  or the isolated \(2q,4q\) cases above occur.

In the isolated cases, [Jump17Odd](A211384Jump17Odd.lean) gives
a composite odd divisor \(u>2500000\) of \(m-1\) with doubling
quotient four or five, whereas all proper divisors of \(u\) at
least 8 have doubling quotient at least six. There is a prime
deletion at \(u\) with this property.

### An eleven-interval bound for every first prime at least five

[Odd17Bound](A211384Odd17Bound.lean) now gives, for \(p<q\le r\),
\(Q_2(pqr)=2\) and no prime-scale decrease before \(2pqr\),
\[
 pq>4\,594\,500,\qquad q\ge2143,\qquad pqr>9\,840\,000\,000.
\]
For \(p\ge5\), \(2^{1945}G<C\) holds throughout. The key comparison
is \(Q_{357}(4890600)>2^{21410}\). [MidLargeRow](A211384MidLargeRow.lean)
breaks the divisors of \(1745944200\) into groups, computes each group's
lcm by kernel reduction and checks the lcm of the resulting integers.

For \(p\ge101\), multipliers \(231,189,357\) on chains of length
\(11,10,12\) give successive exponents \(1369,1443,1783\).
The last estimate gives \(pq>3840000\), hence \(q\ge1950\)
and \(pqr\ge7488000000\). These thresholds allow multiplier \(357\)
on just eleven intervals. For \(5\le p\le100\), the earlier lower
bound on \(pq\) already gives \(q\ge19040\). In this case eleven
intervals ending at denominator 445 suffice.

### A larger pair bound for large triples and two first-crossing tests

For \(101\le p<q\le r\) prime, \(pqr\ge57\,100\,000\,000\),
\(Q_2(pqr)=2\) and no prime-scale decrease before \(2pqr\),
[Odd17High](A211384Odd17High.lean) gives
\[
  2^{2061}G<C,\qquad pq>5\,000\,000.
\]
The previous cutoff supplies \(q\ge2143\). Twelve intervals ending
at denominator 1004 allow the shift to an odd multiple of 4849845.
[Odd17HighRow](A211384Odd17HighRow.lean) compares the lcm of
87 terms at divisors of 2909907000 with the term at 4849845 to
give \(Q_{600}(4849845)>2^{24754}\).

Two separate restrictions allow earlier prime-scale decreases.

* If the first \(d\ge155\) with \(Q_2(d)<4\) is \(4q\) with \(q\)
  prime and no Bad below \(8q\), [Jump17Cap](A211384Jump17Cap.lean)
  gives \(2^{128}<2q\), \(Q_2(q)\in\{9,15,21,27\}\),
  \(Q_2(q-1)<Q_2(q)\), \(Q_2(2q-1)\in\{4,5,6\}\) and
  \(20a(2q-1)<18a(2q)\).
* For \(n\ge7,\ Q_2(n)=2\), [Jump17Precise](A211384Jump17Precise.lean)
  refines the earlier alternative with \(128a(n-1)<a(n)=M(n)\).
  If this large jump and the simultaneous doubling crossing below
  \(2^8\) both fail, the first tripling crossing below \(2^{23}\)
  on bases at least 1000 occurs at \(d>1664100,\ 2d<n\), with
  \(Q_2(z)\ge256\) for every \(500\le z<2d\).
  Two deletions at \(d\) leave cofactors at least 1000 unless
  \(d=2^e,\ s^e P\) or \(343P\), where \(P\) is prime, \(e>0\),
  \(s\in\{2,3,5\}\) and \(s^e<1000\).

### An explicit prime progression and a uniform bound at four

[Edge18Supply](A211384Edge18Supply.lean) proves that for every
\(m\ge2^{127}\) there are at least 100001 primes \(t\) with
\(m<t<4m/3,\ t\equiv11\bmod16\). The [integer weights](A211384Band18Data.lean)
combine a Chebyshev sum with periodic functions of mean zero. The
[twisted sums](A211384Band18Charge.lean) cost only a logarithmic error.
[Band18Scanned](A211384Band18Scanned.lean) and [Band18Grid](A211384Band18Grid.lean)
certify the pointwise inequality by kernel reduction on 30000 grid
points, interpolation between them and a uniform bound beyond the grid.
[Band18Tail](A211384Band18Tail.lean) sums the errors, and
[Band18Count](A211384Band18Count.lean) removes prime powers and handles
both strict endpoints.

For **all** \(m\ge200\), \(a(4m)>20a(m)\). Indeed, at any such prime
\(t\) where \(Q_3(t-1)=Q_3(t)<20\), the quotient must be 16 since
\(12\mid a(3t-3)\) and \(72\mid a(3t-1)\). The gap of twelve would
then be divisible by eight. [Edge18Prime](A211384Edge18Prime.lean)
charges each change of quotient to growth in the interval. The previous
finite-range bound covers \(m\le2^{128}\).

* A first \(d\ge8\) with \(Q_2(d)<4\) at \(2q\) or \(4q\), \(q\)
  prime, forces \(\mathrm{Earlier}(2d)\). The key extra comparison
  in [Low18Binary](A211384Low18Binary.lean) is between \(Q_2(r-1)\)
  and \(Q_2(r)\) for \(r=(3t-1)/2\).
* For \(Q_2(d-1)>2=Q_2(d)\), \(d=32q\) forces
  \(\mathrm{Earlier}(2d)\). At \(d=64q\) this also holds if
  \(d\) is the first quotient below four starting at 8.
  [Edge18Both](A211384Edge18Both.lean) raises the two guaranteed
  cofactor sizes at the first quotient two to 64, and to 81 if
  quotient three has not occurred since index 8.

### Common divisors at the two earlier indices

Write \(G(x,y)=\gcd(a(2x),a(2y))/\gcd(a(x),a(y))\).
At the first \(d\ge7\) with \(Q_2(d)=2\), suppose there is no Bad
below \(2d\). Take pairs of deletions \(x=d/p,\ y=d/q\) with
\(p,q\) distinct prime divisors and \(x,y\ge8\).

* [Dual18Pass](A211384Dual18Pass.lean) proves that either some
  \(G(x,y)\ge5\), or \(d\) is odd, \(a(d)=2M(d)\), \(Q_2(d-1)=3\),
  every cofactor \(d/p\) exceeds 2500000 and has doubling quotient
  three or four, and at least one has quotient four.
* Suppose this is also the first \(Q_2<4\) since index 8. Then some
  \(G(x,y)\ge5\) unconditionally under these assumptions. If no pair
  has \(G(x,y)\ge7\), [Dual18Sharp](A211384Dual18Sharp.lean)
  forces \(d\) odd, every cofactor above 2500000 and all quotients
  in \(\{4,5,6\}\). Three distinct deletions \(x,y,z\) have
  quotients \(4,5,6\) respectively and
  \(G(x,y)=5,\ G(x,z)=4,\ G(y,z)=3\).

For the second claim, choose a minimal nonempty set of deletions
whose doubled terms divide twice the lcm of the original terms.
Each deletion supplies another with a prime power needed for this
divisibility. [Dual18Cycle](A211384Dual18Cycle.lean) gets a cycle with
distinct prime labels. [Dual18Cut](A211384Dual18Cut.lean) bounds
the lcm of pair gains across every nontrivial partition from below by
three halves of the larger of the two lcm ratios. Neither argument
alone excludes large pair gains.

### Two smaller cofactors at each crossing

[Edge18Cross](A211384Edge18Cross.lean) combines both reductions.
If \(n\ge7,\ Q_2(n)=2\) and there is no Bad below \(2n\),
take the **first** \(d\ge7\) with \(Q_2(d)=2\). Two different
prime deletions leave cofactors at least 64 with quotient at least
three. Moreover one of the following holds.

* \(a(d)=M(d)>2a(d-1)\), and two prime deletions leave cofactors
  at least 81 with quotient at least four.
* The first \(m\ge8\) with quotient below four occurs before \(d\).
  It has quotient three and two prime deletions leaving cofactors
  at least nine with quotient at least four. They can be chosen at
  least 16 unless \(m=9q\) for a prime \(q\). In that case
  [Low18Nine](A211384Low18Nine.lean) forces \(Q_2(3q)=5\),
  \(Q_2(m-1)=4\), \(M(m)=5a(3q)\), \(a(2m)=45a(3q)\)
  and \(12\mid a(3q),\ 5\nmid a(3q)\).

[Low18Powers](A211384Low18Powers.lean) excludes \(8q\) at this first
crossing. At \(16q\) it forces \(Q_2(16q-1)=4\), \(a(16q)=12a(8q)\),
\(a(32q)=36a(8q)\), \(90\mid a(8q)\) and \(36\nmid a(8q)\).

In the first alternative suppose \(d\) is a product of three
primes and every pair gain \(G\) from the preceding section is
below seven. [Dual18Triple](A211384Dual18Triple.lean) labels the
three deletions \(x,y,z\) in order of quotients \(4,5,6\).
The three greedy multipliers \(a(i)/M(i)\) are divisible respectively
by \(15,9,6\). This forces \(Q_2(x-1)=4,\ Q_2(y-1)\le5,\ Q_2(z-1)\le7\).
The run at four already satisfies \(Q_2((x-1)/2)\ge6\).

### Prime counts and separation at two small doubling quotients

For \(0<x\le y\le2x\), write \(P=Q_2(x)Q_2(y)\).
[DualGap](A211384SuperTripleDualGap.lean) bounds any set \(S\) of primes
\(t\ge3\) in \((x,y]\) with \(\gcd(a(2t-2),a(2t-1))\ge P\) by
\[
  1947\bigl(|S|+\lfloor Q_2(x)/3\rfloor\bigr)<1000P.
\]
Each prime forces a strict rise of its quotient. [DualRecord](A211384SuperTripleDualRecord.lean)
tracks the successive record quotients, which are multiples of three.
[DualTangent](A211384SuperTripleDualTangent.lean) charges all other
rises using the current record and a tangent bound for the exponential.

Suppose \(p\le q,\ x=pd,\ y=qd\) and both quotients are at most six.
For any positive \(K,B\) and all sufficiently large \(pqd\), either
\(q>2p,\ B a(2pd)<a(qd)\), or \(q\le2p,\ K(q-p)<p\) and there
are at most **sixteen** primes in \((pd,qd]\) in the union of the
classes \(17\bmod264,\ 257\bmod432\). The prime count itself has no
size cutoff when \(q\le2p\).

[DualBands](A211384SuperTripleDualBands.lean) treats drops at \(pqd\)
supported on the two primes \(p,q\), for sufficiently large \(q\)
depending on \(B\). One of the bands
\[
  (y,I)=(3,[0.354q,0.355q]),\qquad (2,[0.510q,0.511q])
\]
works for every integer \(l\in I\). Either \(B Q_p(ld)<Q_p(d)\)
or \(B Q_y(xld)<Q_y(ld)\) for all integers \(1.5p\le x\le1.875p\).
[DualDirect](A211384SuperTripleDualDirect.lean) and
[DualFixed](A211384SuperTripleDualFixed.lean) give variants near the
double and on fixed short lists of multipliers.

### Following a drop back to a proper divisor

For a first doubling quotient below four that is two, assume no
earlier Bad and no pair gain \(G\ge7\). For \(t=5,3,2\) take the least
proper divisor \(u\) attaining the full \(t\)-adic valuation of \(a(d)\).
[Dual18Groups](A211384Dual18Groups.lean) proves that the three \(u\)'s
are composite and have pairwise lcm \(d\). Every deletion containing
the respective \(u\) has quotient \(4,5,6\), respectively.

For \(t=5\), [Dual18Run](A211384Dual18Run.lean) forces either
\(Q_2(u-1)=Q_2(u)=4\) with \(5\mid a(u)/M(u)\), or an earlier
\(u\mid z\) and a prime \(p\) with \(pz\mid d,\ pz<d\) and
\(Q_2(pz)=4<6\le Q_2(z)\). For \(t=3\), either
\(3\mid a(u)/M(u),\ Q_2(u-1)\le7,\ Q_2(u)\in\{4,5\}\) or
a similar decrease from at least seven to four or five occurs.
The two primes in these decreases, if both needed, are distinct.

[Dual18Test](A211384Dual18Test.lean) gives a separate sufficient test
for an actual earlier Bad. Suppose \(d=pqr\) for primes,
\(a(d)=M(d)\) and \(Q_2(d)=2\). Put
\[
 C=\gcd(a(p),a(q),a(r)),\quad g=\gcd(a(2p),a(2q),a(2r))/C,\quad
 A=Q_2(p)Q_2(q)Q_2(r),\quad B=Q_2(pq)Q_2(pr)Q_2(qr).
\]
Then \(\mathrm{Earlier}(2d)\) follows if
\[
 a(pq)a(pr)C\le 2p^2a(p)a(q)a(r)\frac{A}{\gcd(A,Bg)}.
\]
This charges all three singleton quotients to the same missing factor
in the product of pairs. In the odd three-prime configuration with
pair quotients \(4,5,6\) and gains \(5,4,3\) in the order above,
[Dual18Both](A211384Dual18Both.lean) allows the final fraction to be
replaced by \(\mathrm{lcm}(9,A/\gcd(A,60g))\).

### Comparable factors and a prime count beyond the square

[DualComparable](A211384SuperTripleDualComparable.lean) proves for
each \(K\) and all sufficiently large \(p\) that
\[
 p\le q\le Kp\quad\Longrightarrow\quad
 a(\lfloor7p/6\rfloor)a(\lfloor7q/6\rfloor)<a(2pq).
\]
This holds for arbitrary integers. The construction takes
\(k=\lfloor7q/(5p)\rfloor\), then a prime \(t=ks+1\) so that the
coprime terms at \(s\) and \(t\) supply a product at \(st<2pq\).
For primes \(p,q\) with \(Q_2(pq)<Q_2(pq-1)\) and \(Q_2(pq)\le C\),
[DualSemi](A211384SuperTripleDualSemi.lean) therefore forces
\(\gcd(a(p),a(q))<C^2\) in this range. If \(q\le2p\), for each
positive \(D\) one also gets \(D(q-p)<p\) for sufficiently large \(p\).

[DualSquare](A211384SuperTripleDualSquare.lean) gives an effective
result for **all** odd primes \(p<q\le2p\) with the above fall,
\(C=3\) and \(4\le Q_2(p^2)\). For \(G=\gcd(a(p),a(q))\),
\(G^2Q_2(p^2)<81\) and \(G\le4\). There are at most forty primes
\(257\bmod432\) in \((p^2,pq]\). For \(G\ge2\) there are at most
nine primes there in the union of the classes \(17\bmod264\)
and \(257\bmod432\).

### Two prime deletions with cofactors at least 121

[Edge18Verified](A211384Edge18Verified.lean) supplies the checked
certificate to all the results in this section.
Let \(d\) be the first index from 155 onward with \(Q_2(d)<4\).
This is also the first such index from 8 onward. For every prime \(q\),
\[
 d\in\{9q,25q,27q\}\quad\Longrightarrow\quad\mathrm{Earlier}(2d).
\]
These implications give **actual bad steps** below the double.
For example, at \(25q\), [Edge18Odd](A211384Edge18Odd.lean) forces
\(4\le Q_2(5q)<8\) and \(Q_2(5q)\mid279\), an impossibility.

If there is no Bad below \(2d\), two distinct prime divisors of \(d\)
leave cofactors at least 16. Both cofactors can be taken at least 121
unless \(d=cq\) with \(c\in\{16,32,49,64,81\}\) and \(q\) prime.
Each cofactor has doubling quotient at least four.
In particular the larger bound holds for every odd squarefree triple.
[Low18Semi](A211384Low18Semi.lean) proves that if \(d=pq\)
with both primes odd then each exceeds 127.
[Edge18Front](A211384Edge18Front.lean) links these results to the first
quotient two, including when it occurs later.

* At \(49q\), with \(m=7q\), [Edge18Seven](A211384Edge18Seven.lean)
  forces \(M(d)=100a(m),\ a(d)=300a(m),\ a(2d)=900a(m)\),
  \(Q_2(d-1)=4\) and \(\gcd(a(m),100)=1\). This follows from
  \(784a(m)<a(13m)\) by applying the shorter growth estimate twice.
* At \(16q\), [Low18Sixteen](A211384Low18Sixteen.lean) forces at least
  98670 distinct primes \(8q<t<48q/5,\ t\equiv11\bmod16\) with
  \(Q_3(t-1)=Q_3(t)\in\{28,32\}\). At \(r=(3t-1)/2\) their
  \(Q_2(r-1)=Q_2(r)\) must be six or twelve with increments four or
  two respectively. [Low18Blocked](A211384Low18Blocked.lean) gives
  at most seven primes with \(48q+4<5t,\ 3t<32q\) in the union of
  ten classes, including \(43\bmod64,\ 43\bmod96,\ 43\bmod112\).
  The supply result below alone does not guarantee eight such primes.

[Six18Scanned](A211384Six18Scanned.lean) verifies 60 batches of
2500 packed inequalities by kernel reduction.
[Six18Grid](A211384Six18Grid.lean) interpolates the ten possible
changes in each interval of length 90.
[Six18Tail](A211384Six18Tail.lean) charges six tail contributions.
[Low18Rotate](A211384Low18Rotate.lean) and
[Low18Seven](A211384Low18Seven.lean) give at least 100001 primes in
each odd residue class modulo 16 between \(m\) and \(6m/5\)
for \(m\ge2^{127}\). The two applications use residues 11 and 7.

Before the first Bad, \(28a(m)<a(4m)\) for \(m\ge200\), and
\(220a(m)<a(10m)\) for \(m\ge600\). Consequently for every
\(n\ge7\) with \(Q_2(n)=2\),
\[
 a(n)\le110a(\lfloor n/5\rfloor)\quad\Longrightarrow\quad
 \mathrm{Earlier}(2n).
\]
For \(m\ge600\) there are two more estimates.
When \(18m\le5z,\ z\le2d\), \(28a(m)<a(z)\) even without the
no-Bad hypothesis. When \(3m\le d\) and no Bad lies below \(6m\),
\(49a(m)<a(6m)\). These estimates leave the other cases of a
simultaneous loss open.

### Spacing and size of the remaining divisors

Write \(L(2d)\) for the existence of odd \(u,v>1\) with \(uv<d\) and
\(Q_2(u)Q_2(v)>9Q_2(uv)\). At the first doubling quotient below four
since 8, [Edge18Close](A211384Edge18Close.lean) proves \(L(2d)\)
whenever \(d=pq\) for primes \(3\le p<q\le2p\).
If \(L(2d)\) fails, [Edge18Space](A211384Edge18Space.lean) shows that
for \(1416\le x<z<d\) with \(Q_2(z)Q_2(x)\le36\), either
\(z-x\le354\) or \(2x<z\). This uses an odd multiple of 177 in the gap.

Suppose in addition that \(Q_2(d)=2\), there is no Bad below \(2d\)
and no pair gain of at least seven. Then

* [Dual18Div](A211384Dual18Div.lean) gives \(Q_2(x)\le18\) for all
  divisors \(x>1\) and excludes all divisors from 60 through 2500000.
* [Dual18Big](A211384Dual18Big.lean) forces two prime factors above
  2500000 counted with multiplicity, and \(d>6250005000000\).
* [Edge18Sparse](A211384Edge18Sparse.lean) proves that for every
  \(k\mid d,\ k>2500000\), divisors \(x<z\) of \(d/k\) satisfy \(2x<z\).
  In particular if \(pq\mid d,\ p<q\le2p\) for primes \(p,q\), then
  \(d/(pq)\le59\).

Independently, for \(d=pqr\) and \(a(2d)\mid t M(d)\), write
\(x=qr,\ y=pr,\ z=pq\) and \(X=Q_2(x), Y=Q_2(y), Z=Q_2(z)\).
[Dual18Prod](A211384Dual18Prod.lean) gives
\(X\mid tG(x,y)G(x,z)\) and \(XYZ\mid tG(x,y)G(x,z)G(y,z)\).
An earlier binary inequality alone does not establish an earlier Bad.

### Arbitrarily many distinct earlier decreases above the prime square

Let \(p<q\le2p\) be primes with \(Q_2(pq)\le C\) and
\(Q_2(pq)<Q_2(pq-1)\). Fix positive integers \(K,B,C\).
For all sufficiently large \(p\), [DualDistinct](A211384SuperTripleDualDistinct.lean)
gives \(K\) distinct primes \(k\in[3p/4,5p/6]\) and distinct indices \(z=kt\)
satisfying
\[
 q<t,\quad p^2<z<p^2+p\le pq,\quad Q_2(z)\le C^4,\quad B Q_2(z)<Q_2(t).
\]
[DualDilations](A211384SuperTripleDualDilations.lean) takes the first
multiple of each \(k\) after \(p^2\). It works even for composite \(k\).
[DualWide](A211384SuperTripleDualWide.lean) gives \(Q_2(t)>B\)
throughout \([11p/10,7p/5]\). For each fixed \(U\) it also gives
\(B Q_t(x)<Q_t(u)\) for every \(2\le u\le U,\ q\le x,\ tx\le2pq\)
after increasing the threshold for \(p\).

In the special case \(p\ge5\), where \(pq\) is the first doubling
quotient below four since 8 and \(\gcd(a(p),a(q))=4\),
[DualRun](A211384SuperTripleDualRun.lean) and
[DualSharp](A211384SuperTripleDualSharp.lean) force
\(p\equiv q\equiv11\bmod12,\ 4a(2pq)=9a(p)a(q)\).
Every integer in \([p(p-1),pq)\) is composite with quotient four or five.
[DualZone](A211384SuperTripleDualZone.lean) forces \(4pq<t(t-1)\) and
\(5p+3q<4t\) at every prime \(t>2p\). At every prime \(t\ge q\)
with \(t(t-1)\le2pq\) it gives \(a(t(t-1))=a(t)a(t-1)\) and
\(Q_2(t)\mid a(t-1)\). The implications in this paragraph are effective.

### Two recovered quotients and a limit on the descent test

Suppose \(d\ge7,\ Q_2(d)=2\). Let \(p,q\mid d\) be primes, \(P=\max(p,q)\),
\(G=G(d/p,d/q)\), and \(L=\operatorname{lcm}(Q_p(d/p),Q_q(d/q))\).
Let \(L'\) denote the same lcm evaluated at the doubled cofactors.
[Dual18Exact](A211384Dual18Exact.lean) proves \(GL'=2L\).
[Dual18Pair](A211384Dual18Pair.lean) gives the following sufficient
condition for a genuine earlier counterexample, with both quotients
recovered from earlier terms using any two recovery exponents.
\[
 2^{17} L^5 < P^{12}G^5 \quad\Longrightarrow\quad \mathrm{Earlier}(2d).
\]

[Dual18Floor](A211384Dual18Floor.lean) gives either a pair with \(G\ge83\)
or an earlier threshold crossing. The latter means a first \(Q_2<2^{36}\)
from 12000 at some \(i<d\) with two prime deletions above the threshold,
or a first \(Q_3<2^{148}\) from 60000 at \(2i\le d\) with one such deletion.
If neither occurs, [Dual18Contract](A211384Dual18Contract.lean) gives
a pair with both cofactors at least 12000 whose recovered gcd or lcm
shrinks by a factor of at least \(2^{35}\) upon doubling.
For a product of three distinct odd primes, [Dual18Scale](A211384Dual18Scale.lean)
raises the gain bound to 24196933, or 54542684831 if the product of
the two smallest primes is at least 12000.

There is a limitation at the first \(Q_2<4\) from 8. If it occurs at
\(d\) with value two, [Dual18Strict](A211384Dual18Strict.lean) proves
\(Q_p(d/p)>2p^2\) for **every** divisor \(p>1\).
[Edge18Reverse](A211384Edge18Reverse.lean) proves
\[
 P^{13}G^5\le2^{18}L^5,\qquad P^{12}G^5\le2^{17}L^5
\]
for every prime pair. Both conclusions hold without assuming absence
of earlier Bad steps. Thus the displayed sufficient test cannot fire
at this first crossing. [Bit19Verified](A211384Bit19Verified.lean)
extends the second inequality to later quotients of two as well.

### Two cofactors at least 243 at a first drop to two

[Dual18Last](A211384Dual18Last.lean) separates the first doubling
quotient below four into the cases two and three without assuming
there is no earlier Bad. The shapes \(9q,25q,27q\) are impossible for
prime \(q\) in both cases. At three there are two distinct prime deletions
with cofactors at least 121, or one of \(16q,32q,49q,64q,81q\).
At two, [Edge18LargerPair](A211384Edge18LargerPair.lean) raises the
cofactor bound to 243 and both doubling quotients are at least four.

* [Edge18InteriorPair](A211384Edge18InteriorPair.lean) rules out \(125q\)
  and \(128q\). Since \(a(d)=M(d)\), a multiple of \(M(d)\) cannot occur
  strictly between \(a(d)\) and \(a(2d)=2a(d)\). Yet \(a(125)\mid a(200)\)
  and \(a(128)\mid a(192)\) force such a multiple at \(200q\) and \(192q\)
  respectively.
* [Edge18Composite](A211384Edge18Composite.lean) rules out all semiprimes.
  For \(d=pm,\ p\ge3,\ m\ge8\), it also excludes a prime recovered
  quotient \(Q_p(m)\). The identity
  \(2Q_p(m)=Q_p(2m)Q_2(m)\) would factor twice a prime into two integers
  larger than two. At \(169q\) this excludes the forced prime 3851.

### Relative descent below both the top index and the larger doubled cofactor

Take any \(d>2500000\) with distinct prime divisors \(p<q\).
Put \(x=d/p,\ y=d/q,\ A=Q_p(x)Q_2(y),\ D=Q_q(y)Q_2(x)\).
The two quantities \(A,D\) are positive and \(D/A=a(2x)/a(2y)\).
Either of the following conditions gives a genuine smaller counterexample.

* [Edge18Local](A211384Edge18Local.lean) and
  [Edge18RatioPair](A211384Edge18RatioPair.lean) give the test
  \((2p)^{12}D^5<q^{12}A^5\).
  In the recovery formula \(a(d)=B M(d)\), the factor \(B\) cancels
  on both sides, so the two lower-term expressions can be used directly.
* [Edge18FullRange](A211384Edge18FullRange.lean) gives the test
  \(D\le28^j A\) for any \(j\ge1\) with \(4^j p\le q\).

In each case the bad step is at some \(5000000<n<2x\le d\).
The proof uses \(y\ge300\) or \(x\ge8000\), since \(q\le x\) and
\(d=qy\). [Edge18BaseRange](A211384Edge18BaseRange.lean) bridges the
small bases by proving \(a(16000)\ge2^{63}\).
[Edge18Least](A211384Edge18Least.lean) applies both bounds to every
prime pair in a least counterexample with no hypothesis on \(Q_2(d)\).

Even when \(Q_2(x)<Q_2(y)\), the growth of \(Q_q(y)/Q_p(x)\)
always offsets the decrease enough to prevent both tests from passing
in this range. See [Bit19Verified](A211384Bit19Verified.lean) below.

### Opposite sides of two consecutive indices

[Dyn19Growth](A211384Dyn19Growth.lean) proves
\(6a(m)<a(n)\) for \(155\le m\le 2^{127}\) and \(20m\le9n\).
In the part above 2,500,000 the proof certifies three primes congruent
to 17 modulo 24 on each interval. If doubling at such a prime has
quotient less than six, its predecessor has quotient at most two.
Three occurrences force more growth than the assumed upper bound allows.

[Dyn19Adjacent](A211384Dyn19Adjacent.lean) and
[Dyn19Strict](A211384Dyn19Strict.lean) handle odd primes \(p<q\) on
opposite sides of a least bad step \(n\). Write \(kp,\ell q\) for
the two indices \(n-1,n\) in either order and set
\(U=a(kp)/a(p)\), \(V=a(\ell q)/a(q)\).
Then \(V+(k-\ell)<U\), with one possible exception when \(kp=n\),
\(k=\ell+1\) and \(U=V+1\). A strict deficit at any bad step
therefore gives a genuinely smaller bad step. These are comparisons
across adjacent indices. They do not establish a deficit for a pair of
prime factors of the same index.

### A prime-power term under the exact product hypothesis

[Reflect19Progression](A211384Reflect19Progression.lean) assumes a
least bad index \(n\) is `Tight`. This means that \(p-1\mid n-1\)
for each prime factor \(p\) and that the product of \(a(p-1)+1\),
with multiplicities, is exactly \(a(n)\). If \(a(n)\) is a prime power,
then either \(n=p^2\) and \(a(n)=a(p)^2\), or \(n\) has at least
**38 distinct prime divisors**. In the latter case the first two
prime factors \(p<q\) and \(y=n/(pq)\) satisfy
\[
  (p-1)^{37}<qy,\qquad (qy)^{36}\le y^{37}.
\]
There is no prime congruent to one modulo \(p-1\) strictly between
\((q-1)y\) and \(qy\). The count uses the divisibility comparisons
in [Reflect19Cover](A211384Reflect19Cover.lean) and
[Reflect19Count](A211384Reflect19Count.lean). Neither the exact
product hypothesis nor the prime-power hypothesis is known here for
an arbitrary least bad index.

### Simultaneous congruences for three deletions

Suppose \(n\equiv1\pmod6\) is the least bad index. Write
\(a(n)=dP\) and, for each selected composite divisor
\(26\le i<n-1\), write \(P=X_i a(i)\) and choose \(Z_i\mid a(i)\).
Put \(L=\operatorname{lcm}_i(X_iZ_i)\).
[Offset19Round](A211384Offset19Round.lean) bounds the same \(P\)
from both sides using every ordered pair of divisors. Round the lower
bound \(X_v\operatorname{lo}(v)\) up to the first multiple of \(L\)
whose quotient is \(dL\bmod12\). The result cannot exceed
\(X_u\operatorname{hi}(u)\). A violation gives an earlier bad step.

The lower bound on \(a(v)\) is \(a(v-1)+5\) when \(v\equiv1\pmod6\)
and \(a(v-1)+2\) otherwise. The upper bound is \(a(u+1)-5\) when
\(u\equiv5\pmod6\) and \(a(u-1)+M(u)\) otherwise.
[Offset19Triple](A211384Offset19Triple.lean) applies this to
\(pq,pr,qr\) for \(n=pqr\) with all three products at least 26.
One deletion supplies the stronger lower bound. Either all three
do or one supplies the stronger upper bound. The proof does not
force a violation of the rounded inequality.

### Primes congruent to eleven modulo thirty-two

For \(m\ge2^{128}\), there are at least 100001 primes \(t\) with
\(m<t<4m/3\) and \(t\equiv11\bmod32\). The proof combines
[Bit19Count](A211384Bit19Count.lean) with the six checked subranges
in [Bit19Scanned](A211384Bit19Scanned.lean).

[Bit19Data](A211384Bit19Data.lean) contains 257 integer rows.
The coefficients have one slot for each odd residue and one for the
even residues. [Bit19Vector](A211384Bit19Vector.lean) packs each set
of 17 coefficients in 40-bit slots and evaluates 384 consecutive
arguments at a time, repeating constant spans by multiplication.
[Bit19Read](A211384Bit19Read.lean) and [Bit19Mask](A211384Bit19Mask.lean)
justify reading individual inequalities back from the packed integers.
[Bit19Grid](A211384Bit19Grid.lean) supplies the resulting majorant on
the first 2304000 arguments and bounds all later arguments by the total
row cost. These are finite kernel reductions on constants.

At multiples \(z\) of the common denominator used in the proof, with
\(z\ge10^{39}\), [Bit19Tail](A211384Bit19Tail.lean) bounds the error
by \(115520z\) and leaves a weighted sum of at least \(1500z\).
Removing higher prime powers, compensating for rounding the lower
endpoint, and bounding each prime weight by \(10^8\log z\) gives the
stated count.

### Exact classification of the relative descent tests

[Bit19Verified](A211384Bit19Verified.lean) proves, for every \(d\) and
every pair of distinct prime divisors \(p<q\), that **either test passes
if and only if** \(d=39,\ p=3,\ q=13\). In that case the second test
passes with \(j=1\), since \(a(26)=225\le28a(6)=336\). The step at
39 is already excluded by the finite check. In particular, any Bad
step has **no** qualifying pair. Requiring a passing pair at every Bad
step is equivalent to the full conjecture.

The proof uses fourfold growth \(30a(m)\le a(4m)\) for all \(m\ge10\).
For large \(m\), consider primes in the preceding progression.
If \(a(4m)\le28a(m)\), the tripling quotient at each such prime is
below 28. [Reflect19Residue](A211384Reflect19Residue.lean) excludes
a steady quotient using \(360\mid a(3t-1)\). The resulting disjoint
increments each cost at least \(a(m)\). This proves strict growth above
28. Since \(Q_4\) is a product of two integers greater than one, it
cannot equal 29. The smaller arguments are covered separately.

[Reflect19Small49](A211384Reflect19Small49.lean) and
[Bit19Classify](A211384Bit19Classify.lean) give
\[
 q^{49}A^{20}\le(2p)^{49}D^{20}.
\]
The first test therefore fails everywhere, using \(A\le D\) for \(q\le2p\).
For the second, iterate the fourfold bound and handle \(d/q\le4\)
separately in [Bit19Unique](A211384Bit19Unique.lean). The same conclusions
hold after substituting the recovered lower terms by
[Bit19Local](A211384Bit19Local.lean). [Bit19Gains](A211384Bit19Gains.lean)
also excludes the older gcd and lcm test at **every** \(d\ge7\) with
\(Q_2(d)=2\).

There are useful consequences for actual drops \(Q_2(d-1)>2=Q_2(d)\).
[Bit19Thirteen](A211384Bit19Thirteen.lean) proves \(400a(m)<a(13m)\)
for \(m\ge600\), excluding \(d=49q\) with prime \(q\).
[Bit19Cover](A211384Bit19Cover.lean) excludes \(d=2^i q\) for
\(1\le i\le5,\ d\ge8\). At \(d=64q\) a drop forces \(Q_2(32q)=28\),
\(Q_2(d-1)=3\), \(9\mid Q_q(32)\), and \(\gcd(Q_q(32),14)=1\).
None of these conclusions requires minimality.

### Growth after a small doubling quotient

Write Q_k(m) = a(km)/a(m) and L(m) = floor(log₂ m) + 6. The bounds in
`Bit19Compensation` hold without assuming a first drop or a least counterexample.

* If m ≥ 2^127 and Q₂(m) = 2 then 3m < 4000000 L(m) Q₂(y)
  throughout 9m/5 ≤ y ≤ 2m. The separate bound in `Dyn19Root` is
  Q₂(y) > 2500 floor(√m).
* If m ≥ 2^128 and Q₂(m) ≤ 4 then 3m < 2000000 L(m) Q₂(2m) Q₂(m).
  In particular `Bit19After` also proves a(4m−1) > 50000 a(m) here.
  The weaker a(4m−1) > 292 a(m) applies from m = 600 under Q₂(m) ≤ 4.
  The unconditional consequence a(8m) ≥ 150 a(m) starts at 600.

For a prime t > m put r = (3t−1)/2. If a(r) ≤ C a(m) and both a(r)
and a(r−1) are multiples of C, either Q₂ falls at r or a(3t) increases
by at least a(m) from a(3t−3). The sum in `Dyn19Jumps` charges both
kinds of event using a(2r) + a(3t) − Q₂(r) a(m). This controls
alternating falls and rises. The prime counts use the existing certificates
for 11 modulo 16 and 11 modulo 32.

At a drop, meaning Q₂(n) = 2 < Q₂(n−1), `Bit19Squares` excludes 121q and
169q for every prime q. For p = 11 or 13 the cut on Q_p(pq) forces Q₂(pq)
to be at most four, making the subsequent growth too large. For n = 125q
or 128q there is a multiple of M(n) strictly between a(n) and a(2n).
It must equal 3M(n), with a(n) = 2M(n). In the first case the term at
200q makes the reduced numerator M(n)/a(25q) odd, hence at most 49.
This contradicts the eightfold bound. In the second case `at128` in
`Bit19OddTop` forces the three ratios Q₂, Q₃, Q₄ at 64q to be 18, 27, 36
respectively by the same argument and the lower bound on Q₂. The Q₄
value follows immediately by doubling a(n).

### All fixed powers in the relative tests

The following uniform conclusions use the separate Lean 4.36.0 proof of
growth above two. Retain \(A,D\) from the two relative tests. They hold
for every sufficiently large \(d\), simultaneously over its prime pairs
\(p<q\), regardless of any change of the doubling quotients.
The cutoffs may depend on the fixed constants.

* For every natural \(k\), \(q^k A<(2p)^k D\).
* For every \(C,k\) and fixed rational \(u/v>2\), if \(up\le vq\)
  then \(Cq^k A<p^k D\).
* For every natural \(B\), if \(i\ge1\) and \(3^i p\le q\), then
  \(B^i A<D\). This includes the original spacing \(4^i p\le q\).

[OffsetPower](A211384SuperTripleOffsetPower.lean) iterates growth by
\(3^k\) at each tripling, using a larger factor for the first interval.
It also handles small starting indices using superpolynomial growth.
[OffsetEndpoint](A211384SuperTripleOffsetEndpoint.lean) treats ratios
close to two by the elementary inequality
\(x^k-(2y)^k\le k(x-2y)x^{k-1}\) for \(x\ge2y,\ k>0\).
[OffsetBalance](A211384SuperTripleOffsetBalance.lean) uses
\(A\,a(2d/p)=D\,a(2d/q)\) to transfer these estimates.
[OffsetAll](A211384SuperTripleOffsetAll.lean) uses \(d\le(d/p)^2\)
to make the cutoff independent of the chosen pair.

[OffsetPrevious](A211384SuperTripleOffsetPrevious.lean) also shows that
for fixed \(B,H\) and sufficiently large \(x=p^e q\) with primes
\(p\ge3,q\), \(e>0\) and \(p^e\le H\), the relative jump satisfies
\(B(a(x)-a(x-1))<a(x-1)\). In particular, a unit step at \(x+1\)
then gives \(4a(x+1)<5a(x-1)+4\) on taking \(B=4\).

### A large jump at the semiprime before a unit step

Suppose \(n\ge4,\ a(n)=a(n-1)+1,\ 6\mid a(n)\) and \(n-1=pq\)
with primes \(p\le q\). Put \(X=a(p), Y=a(q), g=\gcd(X,Y)\) and
\(j=\gcd(X-1,Y-1)\). The following restrictions apply if
\(5a(n-2)<4a(n-1)\).

* [Reflect19Exclusion](A211384Reflect19Exclusion.lean) and
  [Reflect19PrimeGap](A211384Reflect19PrimeGap.lean) rule out
  \(p-1\mid q\pm1\) and \(q-1\mid p\pm1\).
  There is no unit step at \(t\ge q\) with \((p-1)t<pq\)
  and \(p-1\mid t-1\). Without the congruence, any collection of
  \(k\) such indices with increments at most six still satisfies
  \(25k<4X\) by [Reflect19Budget](A211384Reflect19Budget.lean).
* [Reflect19Split](A211384Reflect19Split.lean) shows \(5g<4h\) for
  each of \(h=j,\gcd(X-1,Y),\gcd(X,Y-1)\). For every unit step at
  \(t\ge p\) with \(t(t-1)<pq\), [Reflect19UnitGrowth](A211384Reflect19UnitGrowth.lean)
  gives \((5g-1)a(t)^2<4XY\) and \(6a(t)<Y\).
  If \(q\le2p\), [Reflect19Comparable](A211384Reflect19Comparable.lean)
  proves \(q<2p-1\) and \(Q_2((q-1)/2)\ge39\).
* For \(r\mid\gcd(p-1,q-1)\) and \(4^i\le r\),
  [Reflect19Common](A211384Reflect19Common.lean) gives
  \(5\cdot30^i g<4j,\ 25\cdot30^i g^2<16(X-1)\).

At a bad double \(n=2d,\ d\ge3,\ Q_2(d)=2,\ a(d)=2a(d-1)+1\)
the jump inequality holds automatically. Then \(a(r)\mid3(g-1)\)
and for \(2\cdot4^i\le r\) the estimates sharpen to
\(4\cdot30^i(a(r)+3)<3j\) and \(5\cdot30^i(a(r)+3)^2<9(X-1)\).
With \(p\) prime and arbitrary \(q\ge3\) such that \(q-1\mid p-1\),
[Reflect19EdgeMultiplier](A211384Reflect19EdgeMultiplier.lean)
instead gives \(a(q)/M(q)+2\le3b\), where
\(b=a(2d-1)/\operatorname{lcm}(a(p),a(q))\). In particular \(b=1\)
forces \(a(q)=M(q)\).

### Quadratic bounds for all divisors and a joint alternative at every drop

[AP19Verified](A211384AP19Verified.lean) proves the following without
a least-counterexample or first-drop hypothesis.

* If \(d\ge7,\ Q_2(d)=2\), then \(Q_p(d/p)>2p^2\) for **every divisor**
  \(p>1\), including composite divisors.
* At a drop \(Q_2(d-1)>2=Q_2(d)\), for each prime divisor \(p\)
  one has \(p^2a(d/p)<M(d)\) and \(p^2\) is strictly below the recovered
  value at every depth in the formula with \(a(d)=B M(d)\).
  For \(d=pqr\) with \(a(d)=M(d)\) the two sufficient tests in
  [Dual18Test](A211384Dual18Test.lean) and
  [Dual18Both](A211384Dual18Both.lean) are impossible under their respective
  hypotheses. In fact [Bit19Three](A211384Bit19Three.lean) proves the
  reverse strict inequality for every divisor of the defect.
* At every drop from index 8 onward, two distinct prime divisors leave
  cofactors at least 243, with just two possible exceptional families.
  In either exception \(d>2^{129},\ a(d)=2M(d),\ Q_2(d-1)=3\).
  For \(d=64q\) with prime \(q\), the ratios \(Q_2,Q_3\) at \(d/2\)
  must be \(28\) and one of \(32,40,48\), respectively.
  For \(d=128q\) they must be \(18,27\).
* The earlier comparison of odd primes \(p<q\) dividing opposite
  sides of a bad step now holds at **every** bad step \(n\).
  If \(kp,\ell q\) are \(n,n-1\) in either order, then
  \(Q_\ell(q)+(k-\ell)<Q_k(p)\) or
  \(kp=n,\ k=\ell+1,\ Q_k(p)=Q_\ell(q)+1\).

The new growth input is \(6a(m)<a(n)\) when \(m\ge155,\ 12m\le5n\).
The finite range comes from [Dyn19Growth](A211384Dyn19Growth.lean).
Starting at \(2^{127}\), [AP19Count](A211384AP19Count.lean) with
[AP19Scanned](A211384AP19Scanned.lean) gives 100001 primes
\(m<t<6m/5,\ t\equiv17\bmod24\). The certificate checks 52 batches
of 250 groups of ten positions. Interpolation covers all 390000
arguments below the tail cutoff. Each inequality is checked by kernel
reduction. [AP19Rise](A211384AP19Rise.lean) needs only three primes
from the interval.

### Growth at a variable fraction of the prime ratio

For fixed integers \(v\ge1,\ k\ge0\), [OffsetFull](A211384SuperTripleOffsetFull.lean)
gives the following for every sufficiently large \(n\) and all \(x,y\ge2\),
in either order.
\[
 (v+1)xy\le vn\quad\Longrightarrow\quad y^k a(x)^2 a(y)<a(n)^2.
\]
[OffsetMass](A211384SuperTripleOffsetMass.lean) uses the prime number theorem
to bound the proportion of primes in \((jb,(j+1)b]\).
[OffsetNarrow](A211384SuperTripleOffsetNarrow.lean) uses the sieve with
that proportion to find a prime just above the larger input and a divisor
of its predecessor with size controlled by the smaller input. Applying
the product estimate twice gives the extra factor in
[OffsetGain](A211384SuperTripleOffsetGain.lean). Growth above two handles
a bounded smaller input, and [OffsetFull](A211384SuperTripleOffsetFull.lean)
uses the endpoint bound to interchange the inputs.

Consequently, at every prime pair \(p<q\) dividing a sufficiently large
\(d\), with \(A,D\) as in the relative descent tests,
[OffsetVariable](A211384SuperTripleOffsetVariable.lean) gives
\[
 t^k a(t)A^2<D^2\quad\text{for all }t\ge2,\ (v+1)pt\le vq.
\]
At the exact spacing \(pt\le q\),
[OffsetExact](A211384SuperTripleOffsetExact.lean) instead has
\((Q_2(d/q)D)^2\) on the right. Thus for any fixed \(C\), the original
strict inequality holds even at \(t=\lfloor q/p\rfloor\ge2\) whenever
\(Q_2(d/q)\le t^C\), by [OffsetThreshold](A211384SuperTripleOffsetThreshold.lean)
applied with exponent \(2C+k\). The large-index thresholds in this
Lean 4.36.0 argument are qualitative.

### Endpoint restrictions at a large semiprime jump

Retain the notation and jump hypotheses above for \(n-1=pq\), \(p\le q\),
and put \(k=\gcd(X-1,Y)\). [Reflect19Joint](A211384Reflect19Joint.lean)
gives \(jkH\mid(g+1)(X-1)\) and \(\gcd(H,j)\mid g+1\) whenever
\(H\mid\gcd(X-1,a(n))\). If \(2^{127}\le q\) and \(2q\le3p\),
[Reflect19Window](A211384Reflect19Window.lean) gives \(Q_2(i)\ge39\)
for every \(q-1\le2i,\ 100i\le51q\).

At the exact bad double \(n=2d\) with \(Q_2(d)=2,\ a(d)=2a(d-1)+1\),
[Reflect19Alignments](A211384Reflect19Alignments.lean) gives
\(25\cdot30^i(a(r)+3)a(s)<18(X-1)\) for \(r\mid\gcd(p-1,q-1)\),
\(s\mid\gcd(p-1,q+1)\) and \(2\cdot4^i\le r\).
Also \(q-p\equiv6\bmod12\). If \(q\le2p\) then \(p+6\le q\le2p-5\).

* At \(q=2p-5\), [Reflect19Upper](A211384Reflect19Upper.lean) forces
  \(p\equiv11,\ q\equiv17\bmod24\). One of \(t=p-1=2s,\ t=p-2=3s\)
  has \(12a(t-1)<5a(t),\ a(t)=M(t)\), with \(s\) composite and
  \(t\) not a prime power.
* At \(q=p+6\), [Reflect19Endpoints](A211384Reflect19Endpoints.lean)
  forces \(36a(t-1)<25a(t),\ a(t)\le3M(t)\) at some \(p<t<q\)
  outside the prime powers and twice or three times a prime.
  This implication also holds under the general jump hypotheses.
  In the exact case with \(p+2\) prime, [Reflect19Lower](A211384Reflect19Lower.lean)
  forces \(9a(t-1)<5a(t)\) somewhere from \(p+3\) through \(p+5\).

### Three quotients at the same prime

Suppose \(n\ge8\) and \(Q_2(n-1)>2=Q_2(n)\). If two distinct prime
divisors leaving cofactors at least 243 are unavailable, set \(m=n/2\).
For a prime \(m<t<4m/3\) put \(r=(3t-1)/2\).
[Bit19Dichotomy](A211384Bit19Dichotomy.lean) shows that all but at most
80 such primes have each of \(Q_2(t),Q_3(t),Q_2(r)\) unchanged from the
preceding index. For \(n=128q\) with \(q\) prime,
[Dyn19Joint](A211384Dyn19Joint.lean) lowers the bound to 50.

For each integer \(k\) with \(10^6 k(\lfloor\log_2 m\rfloor+6)\le3m\),
there are at least \(k-80\) primes with these equalities and
\(t\equiv11\bmod32\). Every such prime satisfies the following.

* [Offset19Sieve](A211384Offset19Sieve.lean) gives \(t\equiv11\bmod96\)
  and \(Q_3(t)\in\{28,32,44,52\}\).
  By [Offset19Sift](A211384Offset19Sift.lean), the only possible divisors
  of \((t-1)/2\) up to 100 are \(1,5,23,41,61\). A pair of prime
  factors at most 100, counted with multiplicity, must be \(5,61\).
* [Offset19TripleShift](A211384Offset19TripleShift.lean) gives
  \(\gcd(Q_2(r),Q_3(t))\mid4\). At \(3(t-1)\) the greedy rule takes
  the first, second or fourth positive multiple of its modulus.
* For \(n=128q\), [Dyn19Patterns](A211384Dyn19Patterns.lean) and
  [Dyn19Rough](A211384Dyn19Rough.lean) give two possibilities. Either
  \(5r>8m\) and \(Q_2\) equals three on \([r,2m)\), or
  \(Q_2(r)=6,\ Q_3(t)=28\), both increments at \(r,3t\) are four,
  and **every** divisor of \((t-1)/2\) larger than one is at least 1063.

The separate growth lemmas at 43 modulo 64 and 43 modulo 96 require a
prime supply in those progressions. No such supply is assumed in the
counts above.

### Large contributions even after doubling one cofactor

Fix \(C,k,A\) and take \(n\) sufficiently large. Suppose that
\(Q_t(n)<Q_t(n-1)\) and \(Q_t(n)\le C\) at an integer scale \(t\ge2\).
These estimates are uniform in \(t\). They require no assumption about
a first drop or about unit steps.

For every divisor \(p>1\), including composite divisors, put
\(L_p=M(n)/a(n/p)\). [OffsetAnyDrop](A211384SuperTripleOffsetAnyDrop.lean)
gives \(p^k a(p)<L_p^2\). Without the bound on \(Q_t(n)\) it gives
\[
 p^k a(p) < Q_t(n)^4 L_p^2 .
\]
The proof uses \(a(2n)\le Q_t(n)^2M(n)\) and
[OffsetDivisors](A211384SuperTripleOffsetDivisors.lean). The latter also
shows that just \(Q_2(n)\le C\) implies \(p^k a(p)<Q_p(n/p)^2\).

Write \(D(u,v)=u/\gcd(u,v)\), \(x=n/p\). For every such \(p\) there is
a prime \(q\ne p\) dividing \(n\) with \(y=n/q>A\),
\(D(a(y),a(x))>A\) and \(a(y)\nmid A!\,a(x)\), by
[OffsetTwo](A211384SuperTripleOffsetTwo.lean). For the least prime
\(p\) dividing \(n\), the reduced numerator and denominator of
\(a(y)/a(x)\) can both be required to have prime powers greater than
\(A\) with distinct bases, by [OffsetMutual](A211384SuperTripleOffsetMutual.lean).
This extends the earlier least-prime comparison for drops to two.

For **odd** \(n\), [OffsetDouble](A211384SuperTripleOffsetDouble.lean)
gives a stronger choice at the least prime. There are distinct primes
\(r,s\) with
\[
 A<r^i\mid D(a(y),a(2x)),\qquad A<s^j\mid D(a(2x),a(2y)).
\]
The first power also divides \(D(a(2y),a(2x))\). Indeed, for any
\(0<z\le 2n/3\), growth from \(z\) to \(2n\) beats any fixed factor.
[OffsetShift](A211384SuperTripleOffsetShift.lean) shows that some
deletion with \(y>A\) must have \(D(a(y),a(z))>A\). Otherwise
\(M(n)\) would divide \(A!\,a(A!)a(z)\). Taking \(z=2x\) is possible
when \(p\ge3\). These arguments in Lean 4.36.0 give no numerical
threshold for \(n\).

### Actual earlier unit steps from short intervals

[Offset19EvenHits](A211384Offset19EvenHits.lean) proves an explicit
alternative for \(m\ge 2^{127}\), \(20m\le9n\). If \(a(n)\le6a(m)\)
then at least **99999 distinct primes** \(m<s<10m/9\) have
\(2s<n\) and a bad step at \(2s\). Each such prime has
\(Q_2(s-1)=Q_2(s)=3,\ a(s-1)\equiv6\bmod12,\ s\not\equiv1\bmod8\).
For \(s\equiv2\bmod3\) the two interior increments sum to three.
The first is even since \(6\mid a(2s-2)\) and \(4\mid a(2s-1)\),
so the unit increment occurs at the even endpoint.

Suppose \(n=64q\) or \(128q\) is a drop with \(q\) prime and
\(m=n/2\). For a steady prime \(m<t<6m/5,\ t\equiv11\bmod32\)
as in the simultaneous count, let \(2r=3t-1\).
If \((t-1)/2\) has a divisor strictly between 1 and 1063, then

* At \(128q\), [Offset19At128](A211384Offset19At128.lean) forces
  100001 distinct even bad steps below \(2n\).
* At \(64q\), [Offset19Promotion](A211384Offset19Promotion.lean) forces
  100000 such steps or \(Q_3(t)=52,\ a(3t)-a(3t-1)=4\).
  In the latter case either \(Q_2(r)=6,\ \Delta a(r)=8,\ a(t-1)\equiv456\bmod540\)
  or \(Q_2(r)=12,\ \Delta a(r)=4,\ a(t-1)\equiv996\bmod1080\).

[Offset19Result](A211384Offset19Result.lean) also shows at \(64q\) that
throughout \(m<t<4m/3\) the only possible composite divisor of
\((t-1)/2\) below 8285 at such a steady prime is 305.
[Dyn19Short](A211384Dyn19Short.lean) treats the shorter interval at
\(128q\) for \(t\equiv11\bmod16\), assuming no Bad below \(2n\).

### Descent when both index quotients and term quotients are consecutive

Suppose \(n=kp,\ n-1=(k-1)q\) with \(3\le p<q\) prime and a bad
step at \(n\). Assume \(Q_k(p)=V+1,\ Q_{k-1}(q)=V\).
Put \(t=q-p,\ G=a(q)-a(p)\).
[Reflect19Adjacent](A211384Reflect19Adjacent.lean) proves that every
\(Q_c\) for \(c<k\) is nondecreasing on \([p-1,q]\).
If \(e a(c)<Q_c(p)\le Q_c(q)<(e+1)a(c)\), let \(x=Q_c(q)-e a(c)\).
For \(j\) primes in \((p,q]\), [Reflect19Stair](A211384Reflect19Stair.lean)
and [Reflect19Charge](A211384Reflect19Charge.lean) give
\(j a(c)+x\le x^2\) and \(\lceil j/2\rceil S\le x\) for each prime
power \(S\mid a(c)\). For an odd prime \(c<k\) with \(c-1\mid p-1\)
and \(Q_c(q)<2a(c)\), violations of these bounds with \(e=1\)
force a bad step at \(cp\) whenever \(Q_c(p)\ge a(c)\), which
[Reflect19Rows](A211384Reflect19Rows.lean) proves automatically.

At the smaller index \(k\), [Reflect19Fall](A211384Reflect19Fall.lean)
gives \(V+1=a(k)B,\ V=a(k-1)D\) and
\[
 Q_t(k-1)-Q_t(k)=G(D-B),\qquad
 D\Delta a(k)=(D-B)a(k)+1,\quad B\le D.
\]
For composite \(k\ge26\), a decrease smaller than \(G\) forces a bad
step at \(k\). For prime \(k\ge3\), either \(V+1\ge a(k)^2\) or
\(V=a(k-1)\). In the second case, write \(k-1=sr\) with \(s\ge2\)
and \(r\) an odd prime satisfying \(r-1\mid p-1\).
[Reflect19Divisor](A211384Reflect19Divisor.lean) gives a bad step at
\(rp\) if \(Q_s(r)\) is prime or less than \(s\) times its least prime
factor.

### Prime counts after the steady sample

At a drop to two at \(128q\) for prime \(q\), set \(m=64q\).
Take a prime \(m<t<4m/3,\ t\equiv11\bmod32\) with steady
\(Q_2,Q_3\) at \(t\) and steady \(Q_2\) at \(r=(3t-1)/2\).
[Dyn19Single](A211384Dyn19Single.lean) bounds the number of rises
of \(Q_2\) on \([r,2m]\) by one. Each rise costs more than
\(14a(m)/3\) out of less than \(8a(m)\) left in the interval.
[Dyn19Shifts](A211384Dyn19Shifts.lean) therefore allows at most one
prime \(r<s<2m\) with \(6\mid a(2s-1)\), counting all such primes
together. There are none if \(14a(t)\ge15a(m)\), \(Q_2(t)=15\),
\(Q_3(t)=32\) or \(Q_2(r)=3\).

At \(64q\) set \(m=32q\). For two high rows at \(t\le u<4m/3\)
as in [Offset19Tail](A211384Offset19Tail.lean), set \(r=(3t-1)/2\)
and \(y=(3u-1)/2\). [Offset19SevenPlus](A211384Offset19SevenPlus.lean)
bounds the number of primes in \((t,u]\) congruent to 5 modulo 7
by \(3+Q_2(r)-Q_2(y)\), hence by nine, and by three when the
endpoint quotients agree. This count holds without excluding earlier
bad steps. Neither count provides a lower bound for primes in the
particular interval.

[Reflect19Through101](A211384Reflect19Through101.lean) also strengthens
the consecutive quotient result above. For \(3\le k\le101,\ p\ge600\)
we have \(a(k)a(p)<a(kp)\). In the aligned case with prime \(k\)
in this range the smaller branch is impossible, and
\(Q_k(p)\ge a(k)^2,\ Q_t(k)+G\le Q_t(k-1)\) with \(t=q-p\).
Together with the composite result, the decrease is at least \(G\)
for every aligned \(26\le k\le101\) without an earlier bad step.

### Factors retained by a single pair through doubling

Let \(d\ge8\) with \(Q_2(d)=2<Q_2(d-1)\). For each prime divisor
\(p\) put \(x_p=d/p,\ U_p=Q_p(x_p),\ V_p=Q_p(2x_p)\).
Write \(D(b,c)=b/\gcd(b,c)\) and set
\[
 S_{pq}=\gcd(D(U_p,U_q),D(V_p,V_q)),\qquad
 L_p=\operatorname{lcm}_{q\mid d,\ q\ {\rm prime}} S_{pq}.
\]
[Bit19PairRows](A211384Bit19PairRows.lean) shows that
\(D(a(x_q),a(2x_p))\mid S_{pq}\) by cancelling the two common
endpoints \(a(d)\) and \(a(2d)\) separately. Hence
\(M(d)\mid a(2x_p)L_p\). Since \(a(2d)\mid4M(d)\),
[Bit19Retained](A211384Bit19Retained.lean) gives
\[
 L_p\mid\gcd(U_p,V_p),\qquad V_p/L_p\in\{1,2,4\}.
\]
For **every** odd \(p\mid d\), [Bit19Largest](A211384Bit19Largest.lean)
finds a distinct prime \(q\mid d\) with \(S_{pq}>1\),
\(\gcd(S_{pq},S_{qp})=1\), and \(V_p\le4 S_{pq}^{\omega(d)-1}\).
For three distinct prime divisors this gives \(S_{pq}\ge\sqrt{V_p}/2\).

Alternatively, fix an odd prime \(r\). [Bit19Preserve](A211384Bit19Preserve.lean)
finds a single \(q\mid d\) with \(r\nmid U_q V_q\).
For every \(p\mid d\) prime and every \(i>0\) with \(r^i\mid V_p\),
we have \(p\ne q\) and \(r^i\mid S_{pq}\). The choice of \(q\)
uses a cofactor attaining the full \(r\)-valuation of \(M(d)\).
It can depend on \(r\) and need not maximize \(S_{pq}\).
Any integer dividing at least one of \(U_p,V_p\) for each prime
\(p\mid d\) must divide four.

[Bit19Reach](A211384Bit19Reach.lean) uses a different comparison at
\(z=\lfloor p/2\rfloor x_p\), which works also for \(p=2\).
Some other prime \(q\mid d\) contributes a power \(r^i>3\)
dividing \(D(a(x_q),a(z))\), with \(v_r(a(x_q))=v_r(M(d))\).
For every recovery exponent in the earlier jump formula, this power
divides the recovered quotient \(M(d)/a(x_p)\) and \(r\) is absent
from \(M(d)/a(x_q)\). [Bit19Routes](A211384Bit19Routes.lean)
constructs a cycle of distinct deletion primes with different
consecutive labels \(r\). These divisibility constraints leave the
size of the compensating growth open.

### Tracking common factors through repeated powers and cycles

Assume \(d\ge8,\ Q_2(d)=2<Q_2(d-1)\) and use \(U_p,V_p,S_{pq}\)
from the previous section. Let \(q\) be one prime divisor of \(d\),
with at least one other prime divisor. Write \(d=q^{e+1}m,\ q\nmid m\).
If for **every** prime \(p\ne q\) dividing \(d\), either \(k\mid U_p\)
or \(k\mid V_p\), then
\[
 k\ \bigm|\ 4\prod_{i=0}^e\frac{a(q^i m)}{M(q^i m)}.
\]
[Track20Peel](A211384Track20Peel.lean) proves the one-factor case.
[Track20Stack](A211384Track20Stack.lean) treats repetitions. At each
level, every proper divisor obtained by deleting a prime other than
\(q\) already contributes to the lcm over the other rows. The same
argument replaces four by any \(C\) with \(a(2d)\mid C M(d)\).

[Odd20Circuit](A211384Odd20Circuit.lean) chooses the successor of a
deletion prime by fixing a single cofactor of maximum valuation for
each label prime. Thus **all** prime labels on the cycle can be taken
distinct. For each fixed odd prime, [Odd20Core](A211384Odd20Core.lean)
finds one cofactor whose term retains all powers appearing at doubled
divisors. On an odd triple, the full power of three occurs in a
semiprime rounding multiplier. In the earlier \(4,5,6\) configuration
at \(qr,pr,pq\), if \(Q_2(p),Q_2(r)\) are even, then 18 divides
both the rounding multiplier at \(pr\) and the defect. Unless
\(v_2(a(q))>\max(v_2(a(p)),v_2(a(r)))\), 36 divides the defect.
See [Odd20Parity](A211384Odd20Parity.lean).

Assume additionally that \(Q_2(x)Q_2(y)\le9Q_2(xy)\) for all odd
\(x,y>1\) with \(xy<d\), the absence of BinaryLoss below \(2d\).
For \(0<x\le z-16,\ z\le d\), [Odd20Growth](A211384Odd20Growth.lean)
gives \(2(z-x)^{29}a(x)<3\cdot36840016^{29}a(2z)\).
The [seed](A211384Odd20Spread.lean) is the certified value at 2302501.
[Odd20Wide](A211384Odd20Wide.lean) obtains a cycle with every
label power \(r^i>180\). For odd \(d\), [Odd20Merge](A211384Odd20Merge.lean)
obtains a cycle with \(r^i>82\) **and** \(r^i\mid S_{pq}\) on every
edge, keeping the original comparison at \(\lfloor p/2\rfloor d/p\).
The cycles may differ. These conditions do not yet exclude all cycles.

### Locating the decreases for consecutive quotients

Take a bad \(n=(l+1)p,\ n-1=lq\) with odd primes \(p<q\) and
\(Q_{l+1}(p)=V+1,\ Q_l(q)=V\). Write \(t=q-p\).
[Aligned20Grid](A211384Aligned20Grid.lean) gives an integer \(B>0\)
with \(a(q)-a(p)=B a(t)\). Then
\[
 Q_l(t)=BV,\quad Q_{l+1}(t)=B(V+1),\quad
 Q_l((l+1)t)=V,\quad Q_{l+1}(lt)=V+1.
\]
For \(L,K,T>0\), call a comparison local to \(L,K,T\) if it compares
\(Q_r(z)\) with \(Q_r(sz)\), where \(z=Txy\), \(rx\mid L,\ sy\mid K\)
and \(r,s\) are primes. If no such comparison for \(l,l+1,t\)
strictly decreases, [Aligned20Rectangle](A211384Aligned20Rectangle.lean)
gives equality for **all** of them, including composite scales.
[Aligned20Binary](A211384Aligned20Binary.lean) then gives an odd prime
\(s\) and \(z\) divisible by \(t\) with \(2sz=n-l-1\),
\(Q_2(sz)=Q_2(z)\) and \(Q_2(st)=Q_2(t)\).

[Aligned20Localized](A211384Aligned20Localized.lean) proves that when
\(l=r^2\) and either \(l\) is odd or \(5\mid l+1\), there is a strict
decrease local to \(r,r,T\) for \(T=t,rt\) or \(q-1\). Indeed otherwise
\(V\) is a square, impossible modulo three or seven respectively.
For general \(l\), [Aligned20Internal](A211384Aligned20Internal.lean)
considers only prime pairs dividing \(l\), with base a multiple of \(t\)
and the full product dividing \(l^2t\) or \(l(l+1)t\). In the absence
of such a decrease, every factorization \(l=rs\) satisfies
\[
 Q_r(t)=Q_r(p-1)=Q_r(q-1),\qquad V=Q_r(t)Q_s(t)=Q_l(t).
\]
This forces \(B=1\). If there is no Decrease below \(n\) at all,
[Aligned20Cap](A211384Aligned20Cap.lean) gives \(t\ge6000\) and
\(Q_2(t)\ge2^{36}\). Here Decrease requires at least one odd prime
and a base greater than one.

### A common bound for decreases on different scales

Let \(0<p\le q\) and \(T,z\) be nonnegative integers. Write
\(D_c(i)=\max(0,Q_c(i)-Q_c(i+1))\).
[Direct20Drop](A211384Direct20Drop.lean) proves
\[
 \sum_{i=p}^{q-1}\max_{1\le c\le z}
 \left\lfloor T/a(c(i+1))\right\rfloor D_c(i)
 \le \lfloor T/a(p)\rfloor-\lfloor T/a(q)\rfloor.
\]
The empty maximum is zero. Subtract \(wQ_c(i)\) from the first
floor at \(i\), for any \(w\) with \(w a(c(i+1))\le T\). The
remainder is \(\lfloor(T-wa(ci))/a(i)\rfloor\), nonincreasing across
that step. At a bad \(n\) with \(a(n)=U a(p),a(n-1)=V a(q)\), taking
\(T=a(n-1)\) gives \(U-V-1\) on the right.
For \(a(n-1)=U a(p),a(n)=V a(q),p\ge2\), take \(T=a(n)\) to get \(U-V\).
When \(p<q\) are odd primes and \(p-1,q-1\) have a common positive
multiple below \(n-1\), [Direct20Bridge](A211384Direct20Bridge.lean)
also gives \(U=V+1\) or \(a(q)-a(p)<(U-V)^2\) in the first orientation,
and \(a(q)-a(p)\le(U-V+1)^2\) in the second.

Select any \(3j\) distinct primes in \((p,q]\), with \(p\ge2\), where
\(Q_c\) changes. For \(d^3\le a(c)\) and \(w a(cq)\le T\),
[Direct20Stair](A211384Direct20Stair.lean) gives
\[
 w(Q_c(p)+jd)\le wQ_c(q)+(d+1)(\lfloor T/a(p)\rfloor-\lfloor T/a(q)\rfloor).
\]
The [three-pair determinant](A211384Direct20Three.lean) handles
nondecreasing runs. For three pairs \(x<y\le u<v\le w<z\) with
\(R\mid xy,uv,wz\), its value is positive, divisible by \(R\) and
strictly below \((z-x)^3\).

[Direct20Align](A211384Direct20Align.lean) proves that for \(3\le c\le14\),
\(c\mid i,\ 26\le i,\ i+c<n\), absence of an earlier bad step gives
\(a(i+c)-a(i)\ge2a(c)\). This propagates from \(c\) to \(rc\) if
\(a(rc)<2r a(c)\). At an aligned pair from the preceding section,
if there is no Decrease below \(n\), write \(t=q-p=2r\).
[Direct20Witness](A211384Direct20Witness.lean) forces
\(Q_r(2l)>Q_r(2(l+1))\), and a prime \(s\) and even \(d\) with
\(sd\mid t,\ Q_s(ld)>Q_s((l+1)d)\). These bases need not divide
one another. [Direct20Record](A211384Direct20Record.lean) shows that
for all \(b\mid l,\ 2\le j\le t/2\), one has \(Q_b(j)\le Q_b(t)\).
For odd \(b\) this holds up to \(j=\lfloor(q-1)/l\rfloor\).

### Two distinct primes on opposite sides of a prime square root

Write \(Q_k(d)=a(kd)/a(d)\). For a bad prime square let \(X=a(p)\),
\(Y=a(p-1)\), and \(a(p^2-1)=Y(XH+1)\). No minimality or restriction
on the factorization of the terms is needed in the following test.

* [Track20TwentyFour](A211384Track20TwentyFour.lean) proves that
  \(H\le4\) forces distinct primes \(r\mid p-1,\ s\mid p+1\) and a
  base \(z\) with \(24\mid z,\ rsz\mid p^2-1,\ Q_r(sz)<Q_r(z)\).
* [Track20Exponent](A211384Track20Exponent.lean) proves that if this
  fails, either there is a Decrease at product at most \(12(p+1)\),
  or \(H\ge2^{43}\) and, for \(p\ge48001\), \(H\ge2^{228}\).
  Indeed, split \(p^2-1=24xy\) with \(x,y\) coprime and dividing
  \(p-1,p+1\), respectively. Without the indicated decrease,
  \(a(24x)a(24y)\le216a(p^2-1)\). The two factors on the left
  are obtained from \(p-1,p+1\) by three doublings and one tripling
  in total. [Track20Split](A211384Track20Split.lean) gives a
  factor of at least 1050 in the product even without assuming
  any earlier quotient comparisons.
* [Track20Distinct](A211384Track20Distinct.lean) gives the comparison
  at base divisible by eight from \(a(p^2)=X^2\) alone. This equality
  already forces a bad step and \(H=1\), so the factor 24 applies too.
  [Track20Before](A211384Track20Before.lean) gives a separate test
  inside \((p-1)^2\). Write \(j=(p-1)/2\). Unless a doubling quotient
  crosses below the threshold of TriOnly along an odd prime by \(p-1\),
  \(16Q_j(4j)\le6Q_j(4)\) and there is a decrease local to \(j,j,4\).
  [Track20Sides](A211384Track20Sides.lean) instead uses \(j,j+1,4\).

[Track20Last](A211384Track20Last.lean) proves a simultaneous
divisibility result. In the exact case, if \(d\mid p-1\) and
\(Q_p(d)>X\), take the largest \(d\mid z\mid p-1\) with \(Q_p(z)>X\).
Then \(z<p-1\), \(Q_p(z)=kX\) with integral \(k>1\), and for **every**
\(q>1\) with \(qz\mid p-1\) we have
\[
 Q_p(qz)=X,\qquad Q_q(z)=k Q_q(pz).
\]
More generally put \(Q_p(p-1)=cX\) and use the threshold \(cX\).
Then \(k>c\) and \(k Q_q(pz)=i Q_q(z)\) for some \(1\le i\le c\).
[Track20Cone](A211384Track20Cone.lean) gives a Decrease for every
exact prime square, including when the threshold test at two fails.
A decrease alone does not yet give a smaller bad step.

### Rigidity of the denominators at an odd multiple

Let \(kp,2e\) be the two indices of a bad step in either order,
where \(p=2j+1\) is prime and \(j,k\ge2\). Set
\(U=Q_k(p), L=Q_2(e), X=a(kj), Y=a(2j), D=a(e)-X\), and
\[
 P=\frac{U}{\gcd(U,X)}\frac{L}{\gcd(L,Y)}.
\]
[Direct21Rigid](A211384Direct21Rigid.lean) proves
\(P\le L,\ PD\le U\) imply \(P=1\). Under these tests
\(w=\gcd(X,Y)/a(j)\) satisfies
\(Q_2(j)=wL,\ Q_k(j)=wU\). If \(w>1\),
[Direct21Actual](A211384Direct21Actual.lean) finds an odd prime
\(r\) and \(s\) with \(rs\mid k\) and \(Q_2(rjs)<Q_2(js)\).

[Direct21Det](A211384Direct21Det.lean) treats the residual
\(LX-UY=U\pm1-LD\) and generalizes two to an arbitrary divisor
of \(p-1\). A nonzero residual has magnitude at least
\(\gcd(LX,UY)\). At zero the quotients on both sides are unchanged
from the corresponding predecessor multiples, and the doubling
quotient is constant on \([kj,e]\). The bounds on \(P\) are
sufficient conditions. They have not been established at all bad steps.

### Odd indices with no earlier decrease

At an odd bad \(n\) with no Decrease, write \(p\) for its least
prime factor and \(x=n/p\). [Odd21Large](A211384Odd21Large.lean)
gives \(2^{14}a(x)a(p)<a(n)\). More generally,
[Odd21Chain](A211384Odd21Chain.lean) gives
\[
  2^{14m}a(x)\prod_{i=1}^m a(p_i)\le a(x\prod_{i=1}^m p_i)
\]
for any odd \(x\ge2237\) and list of odd primes whose product
times \(x\) is at most \(n\).

In particular every Tight counterexample from GreedyMixedSplit
forces a Decrease. All its prime factors exceed 101.
At a least bad index which is Tight, [Odd21Pair](A211384Odd21Pair.lean)
gives, for every ordered pair of primes with \(pq\mid n\), a decrease
local to \(q,\lfloor(p-1)/2\rfloor,2\), \(p,\lfloor(q-1)/3\rfloor,3\)
or \(p,\lfloor(q-1)/4\rfloor,4\), or all of
\[
 q\equiv11\pmod{12},\ q-1>2500000,\ Q_2(q)=3,\ Q_2(q-1)=2,
 \quad Q_2((q-1)/2)\ge15,\ Q_2(2(q-1))\ge147.
\]

### Exact increases at the end of the interval

Use the aligned setting \(n=(l+1)p,\ n-1=lq\) above, and put
\(t=q-p\). If \(l=rs\) is odd, \(s\ge2\) and there is no Decrease,
[Aligned21Lift](A211384Aligned21Lift.lean) gives
\(Q_r(i)=Q_r(t)\) for every \(s(p-1)\le i\le sq\).
[Aligned21Prefix](A211384Aligned21Prefix.lean) gives
\(Q_x(rt)=Q_x(t)\) even for \(1\le x\le s\) not dividing \(s\).

For any aligned step, [Aligned21Reverse](A211384Aligned21Reverse.lean)
shows that \(Q_r(i)\) is nonincreasing while \(n-l-1\le ri\le n\)
for every \(1\le r\le l+1\). Now write \(rs=l+1,\ r,s\ge2\),
\(A=Q_s(p-1), F=Q_r(s(p-1))\). For prime \(s\),
[Aligned21Round](A211384Aligned21Round.lean) gives
\[
 Q_s(p)=A \iff a(s)\mid A\ \text{ and }\
 a(sp-1)<a(s(p-1))+A.
\]
The actual increase here matters. For odd \(s\) the sum of the greedy
moduli already exceeds \(A\) from its last summand alone, by
[Track20Barrier](A211384Track20Barrier.lean).
Whenever \(Q_s(p)=A\), [Track20Replace](A211384Track20Replace.lean)
proves \(FA=V+1\) and
\[
 a(n-1)+1=a(n-r)+F\big(a(sp)-a(sp-1)\big).
\]
In particular a difference less than \(2F\) gives descent.
[Aligned21Test](A211384Aligned21Test.lean) increases the threshold
to \((a(c)+1)F\) when \(c\mid p-1,\ c\mid s-1,\ a(c)\mid A-1\).
Independently, if \(Q_r(sp) M(sp)\le a(sp-1)\),
[Track20Decide](A211384Track20Decide.lean) makes a bad step at \(sp\)
equivalent to \(a(n-1)+1=a(n-r)+Q_r(sp)\).

### A bound on the smaller greedy multiplier without alignment

For any bad \(n=kd,\ k\ge2\) with \(d\ge26\) composite, let
\(Y=a(d-1), K=Q_k(d), L=Q_k(d-1), T=a(n-1)+1-a(n-k)\) and
\(g=\gcd(K,Y)\). If \(K,T\le Y\), [Track20Reverse](A211384Track20Reverse.lean)
gives a bad step at \(d\) precisely when \(L=K,\ T<2K\).

Without those two size assumptions, suppose \(|T-K|<g\).
Both quantities are multiples of \(g\), so \(T=K\).
[Track20Weight](A211384Track20Weight.lean) proves descent if
\(a(d)/M(d)>g\). In fact, if no earlier index is bad,
[Track20Sharp](A211384Track20Sharp.lean) proves \(a(k)\mid K\)
and there is a positive integer \(w\) with
\[
 a(d)=Y+1+(Y/g)w,\quad L=K+(K/g)w,\quad
 (a(d)/M(d)-1)w<g.
\]
It remains to force a suitable interval or exclude its exceptional parameters.

### Determining an exact interval from earlier terms

Let \(2d\) be bad, \(d\ge3,\ X=a(d), A=a(2d-2), J=M(2d-1)\),
\(K=Q_2(d)\) and \(T=a(2d)-A\). For positive \(c\), \(0\le m\le X\)
with \(c(J+1)<X,\ cAm\le X(X-m)\),
[Direct22Normalize](A211384Direct22Normalize.lean) gives
\[
 T=Km\ \iff\ X-m\mid cA.
\]
In this case \(X-m\mid A\). Taking \(m=X-a(d-1)\) makes the
divisibility automatic. With \(c=1\) the second size condition is
\(Q_2(d-1)m\le X\), and [Direct22Earlier](A211384Direct22Earlier.lean)
gives \(K=Q_2(d-1)\). If \(d\ge26\) is composite and
\(J+1<2Q_2(d-1)\) as well, this proves descent to \(d\).
[Direct22Power](A211384Direct22Power.lean) supplies \(J+1<X\)
for \(d\ge10\) when \(2d-1\) is a prime power.

### Gaps inside a block with exact increase

Let \(k=rt,\ d\ge2,\ K=Q_k(d)\), and suppose
\(a(kd)=a(k(d-1))+K,\ 0<k,\ K\le a(d-1)\).
[Track20Shared](A211384Track20Shared.lean) gives
\(\gcd(a(kd),a(k(d-1)))=K\). For **every** such factorization
write \(F=Q_r(td), S=Q_t(d), R=Q_r(t(d-1)), H=a(t(d-1))\).
Then \(U=a(td)-H\ge S\). By [Track20Transmit](A211384Track20Transmit.lean),
either \(F=R,\ U=S,\ a(t)\mid S\), or
\(F<R,\ FU\ge H+K,\ U\ge S+H/\gcd(H,F)\).

If \(a(d)=a(d-1)+1\), put \(A=Q_t(d-1)\), so \(K=RA\).
At every \(t(d-1)<i<td\), put \(D=a(i)-H\).
[Track20Gap](A211384Track20Gap.lean) and [Track20Step](A211384Track20Step.lean)
show that either \(D>A^2\) or \(D<A\). In the latter case \(Q_r\)
is constant through \(i\) from the left endpoint and
\(a(kd)-a(ri)=R(A-D)\). In particular when \(t=2\) and \(2d-1\)
is prime, this last difference at \(i=2d-1\) is at least \(K/2\).

For \(d\ge26,\ r,t\ge2\), also assume \(a(kd)-a(r(td-1))=F\)
and that \(td\) is not bad. Then [Track20Second](A211384Track20Second.lean)
and [Track20Interior](A211384Track20Interior.lean) give
\[
 F<P=Q_r(td-1)<R,\quad \gcd(P,R)\mid F,\quad
 A^2+A\le a(td-1)-H .
\]
Thus [Track20Double](A211384Track20Double.lean) excludes the nested
equalities at \(t=2\) when \(2d-1\) is prime. In this case the two
consecutive unit steps ending at \(2d\) are already impossible modulo
three. These results do not assume the large index is bad.

### A localized decrease for every small prime product

[Odd22Pair](A211384Odd22Pair.lean) proves the following without any unit
step assumption. Let \(11\le p\le q\) be primes, possibly equal.
If \(a(pq)\le3a(p)a(q)\), then there are primes \(r\mid p-1\)
and \(s\mid u\), at least one odd, with \(u=q\pm1\) and a multiple
\(z\) of 8 such that
\[
rsz\mid(p-1)u<pq,\qquad Q_r(sz)<Q_r(z).
\]
Here \(Q_k(d)=a(kd)/a(d)\). The theorem `tight_pairs` applies this
to every such pair dividing a tight index.

### Restrictions at both ends of an aligned step

For an aligned bad step \(n=(l+1)p,\ n-1=lq\) with odd primes \(p<q\),
write \(Q_{l+1}(p)=V+1,\ Q_l(q)=V\). [Track20Third](A211384Track20Third.lean)
excludes prime \(V\). When \(l\) is odd, \(V\equiv2\pmod3\) and
each prime \(t\mid l\) gives a proper divisor \(a(t)\mid V\) with
\(a(t)\equiv1\pmod3\).

* If \(a(n-1)=r^k\) for a prime \(r\),
  [Aligned22Sharp](A211384Aligned22Sharp.lean) and
  [Track20OddPower](A211384Track20OddPower.lean) give \(r\equiv5\pmod6\),
  \(V=r^j,\ a(q)=V^{d-1},\ k=jd\) for odd \(j\ge3\) and \(d\ge7\)
  with \(d\equiv1\pmod6\). Thus \(k\) is odd and composite, at least 21.
  Every prime \(t\mid l\) satisfies \(a(t)=r^{2i}\) with \(0<2i<j\).
* If \(a(n)=r^k\) for a prime \(r\), [Aligned22Index](A211384Aligned22Index.lean)
  gives \(V+1=r^j,\ a(p)=(V+1)^d,\ k=j(d+1)\) for a positive multiple
  \(d\) of 3. [Aligned22Smooth](A211384Aligned22Smooth.lean) excludes
  \(k=2^u3^v\) with \(u\le1\). If \(V+1\) is prime,
  [Aligned22Both](A211384Aligned22Both.lean) forces \(l+1\) prime above
  101, \(V=a(l),\ V+1=a(l+1)\), and a quotient decrease.

### Prime-power predecessors without aligned quotients

For any unit step \(n\ge5\) with \(a(n-1)=r^k\) for a prime \(r\),
[Track20Shift](A211384Track20Shift.lean) and [Track20General](A211384Track20General.lean)
force \(n\) even, \(n-1\) composite, \(r\equiv2\pmod3\), and odd \(k\ge3\).
Every prime \(t\mid n-1\) satisfies \(a(t)=r^{2i}\) for \(0<2i<k\).
[Track20Common](A211384Track20Common.lean) proves
\(\gcd(a(t-1),a(n))\mid r^{\gcd(i,k)}+1\), hence
\((a(x)-1)^2\le a(t)\) for \(x\mid\gcd(t-1,n)\).
[Track20Unpaired](A211384Track20Unpaired.lean) excludes \(t-1\mid n\)
for \(t\ge5\) and \((t-1)/2\mid n\) for \(51\le t\le4{,}999{,}999\).

Let \(p\) be the least prime factor of \(n-1\), \(x=(n-1)/p\), and
\(J=a(n-1)-a(n-2)\). [Track20Prior](A211384Track20Prior.lean) and
[Track20PrimeWeight](A211384Track20PrimeWeight.lean) give
\(J\le M(n-1)=a(x)\) and \(a(p)J\le a(n-1)\). For prime \(x\) the
odd exponent gives the stronger \(r a(p)J\le a(n-1)\).

For a bad double \(n=2d,\ d\ge10\) with this prime-power predecessor,
[Track20Half](A211384Track20Half.lean) gives \(Q_2(d)\le Q_2(d-1)\).
If \(d\ge26\) is composite, the two inequalities
\(Q_2(d-1)(a(d)-a(d-1))\le a(d)\) and \(a(x)+1<2Q_2(d-1)\)
suffice for descent to \(d\). The prime-power hypothesis and these
two inequalities remain restrictions on this descent argument.

### A prime-square predecessor and its exponent quotient

Assume \(2d-1=p^2\) for an odd prime \(p\), \(a(2d)=a(p^2)+1\),
and \(a(p^2)=r^k\) for prime \(r\). [Track20SquareJump](A211384Track20SquareJump.lean)
writes \(a(p)=r^e\) with even \(e>0\), \(2e<k\). Put \(t=\lfloor k/e\rfloor\)
and \(j=k\bmod e\). Then \(j\) is odd and
\[
 a(p^2)-a(p^2-1)=r^j,\qquad a(2d)-a(2d-2)=r^j+1.
\]
[Track20DivisorTest](A211384Track20DivisorTest.lean) gives
\(\gcd(Q_y(x),r^e-1)\mid t\) whenever \(p-1\mid x,\ xy=p^2-1\).
This includes \(x=d-1\) and \(x=p-1\). The proof cancels \(r^j\)
and reduces the geometric sum modulo the common divisor.

If \(2d\) is bad, \(d\ge10\), \(G=a(d)-a(d-1)\), and \(Q_2(d-1)G\le a(d)\),
[Track20SquareHalf](A211384Track20SquareHalf.lean) shows the two doubling
quotients agree, \(Q_2(d)G=r^j+1\), and \(r+1\mid Gt\). More generally
\(r^v+1\mid Gt\) whenever \(2v\mid e,\ v\mid j\).

### Descent at a square or along a longer chain

At a bad \(n\), let \(p\ge7\) be prime with \(p^2\mid n,\ p^2<n\)
and \(p^2-1\mid n-1\). [Track20Cofactor](A211384Track20Cofactor.lean)
gives a smaller bad step at \(p^2\) whenever \(a(p^2)=c\,a(p)^m\)
with \(c\le a(p)\). Only \(c=1\) and \(c=a(p)\) are possible.
Indeed the positive jump below \(a(p)-1\) is congruent to \(c\)
modulo \(a(p)-1\) and coprime to \(a(p^2)\).

For a composite \(d\ge26,\ k\ge2,\ d^k\le n\), put
\(X=a(d),\ Y=a(d-1),\ g=X-Y,\ L=\max(g,\gcd(Y,a(d^{k-1})))\).
[Track20ChainLoss](A211384Track20ChainLoss.lean) proves
\(X^k\le gL^{k-2}a(d^k)\) by comparing each power with the preceding
multiple of \(d-1\). [Track20ChainTest](A211384Track20ChainTest.lean)
gives descent to \(d\) if
\[
 g^k a(n)\le X^k,\qquad g\ge2\ \Longrightarrow\ L^{k-2}<g^{k-1}.
\]
At a bad step with \(a(n)=XH\), the first inequality follows from
\(g^kH<X^{k-1}+b\) for any \(b\mid\gcd(Y,a(n-1))\).
In the equality case \(g^ka(n)=X^k\), [Track20Root](A211384Track20Root.lean)
needs only \(d^{k-1}\mid n\) in place of the bound on \(L\).
All of these tests allow \(d-1\nmid n-1\).

### Localizing a rise when the previous index is a semiprime

Take primes \(5\le p\le q,\ 2d-1=pq\).
[Odd23Rise](A211384Odd23Rise.lean) proves \(a(d)\le M(pq)+1\)
forces a quotient decrease strictly below \(d\), even without a unit
step. The inequality is necessary at a bad \(2d\) if \(Q_2(d)>Q_2(d-1)\).
Either there is a decrease at scale two or three by \(2(q-1)\), or
there are primes \(r,s\), at least one odd, and a base \(4\mid z\)
with \(Q_r(sz)<Q_r(z)\), \(r\mid v,\ s\mid u,\ 2rsz\mid vu\).
Here \(u=q\pm1\) and \(v=p-1\), allowing also \(v=p-3\) for \(p<27\).

### Two rounding congruences at a bad double

At a least bad \(2d\) with \(d\ge26\) composite put \(X=a(d)\),
\(L=Q_2(d-1),\ J=M(2d-1),\ R=M(2d)/X\).
When \(J+1<2L\), [Direct23Least](A211384Direct23Least.lean) gives a
positive drop \(s=L-Q_2(d)\) with \(sX/M(d)<L\).
If \(L M(d)\le M(2d)J\), then \(s<RJ\) and the two congruences
\(s\equiv L\pmod R,\ sX\equiv LX-1\pmod J\) determine it uniquely.
[Direct23Reduce](A211384Direct23Reduce.lean) also gives a descent
criterion after multiplying and reducing both congruences.

### Increasing the cutoff at a prime upper quotient

In the aligned case with \(V+1\) prime, [Aligned23Bound](A211384Aligned23Bound.lean)
gives either \(l+1\ge269,\ V+1\ge8156017\), or
\(l+1\in\{181,193\}\) and \(a(q)-a(p)\ge10^{57}\).
If \(a(n)=r^k\) for prime \(r\), the two exceptions require
\(13757436720720\mid k-1\) and \(118577659200\mid k-1\), respectively.
The common calculation in [Aligned23Block](A211384Aligned23Block.lean)
uses every \(c\mid q-p\). If \((V+1)Vx\mid a((l+1)lc)\), then
\(x\mid a(q)-a(p)\).

### Descent through 1170 in the aligned prime case

[Aligned24Minimum](A211384Aligned24Minimum.lean) gives genuine descent
when \(V+1\) is prime and either \(l+1<1171\) or \(V+1<6914163110401\).
There is no bound on \(p,q,n\) and no hypothesis on earlier quotient
decreases. This includes both exceptions 181 and 193 above.

Let \(u=(l+1)(p-1)\). Here \(a(u+l)=a(u)+a(l)\) and \(2l(l+1)\mid u\).
[Aligned24Force](A211384Aligned24Force.lean) shows that if \(y>l\),
\(a(y)\mid a(u)\), and \(y\le l+\gcd(y,u)\), then \(y\mid u\).
For \(y<l\) with \(y\mid u,\ a(l)\le2a(y)\) the same equality holds
at width \(y\). The certificates use these two rules to force narrower
intervals, together with simultaneous congruences where needed.

### Equality and strict growth along powers

Retain \(d\ge2,\ k\ge2,\ d^k\le n,\ X=a(d),\ Y=a(d-1),
g=X-Y,\ L=\max(g,\gcd(Y,a(d^{k-1})))\).
[Track20StrictChain](A211384Track20StrictChain.lean) includes equality
at the previous boundary. If \(g^k a(n)\le X^k\) and
\(L^{k-2}\le g^{k-1}\), then \(n=d^k,\ g=1,\ a(n)=X^k\).
No divisibility by \(d\) is required for this conclusion.

If \(d^3\le n,\ g^3a(n)\le X^3,\ g\ge2\),
[Track20CubeLeft](A211384Track20CubeLeft.lean) and
[Track20CubePass](A211384Track20CubePass.lean) give
\[
 g^2<\min(\gcd(Y,a(d^2)),\gcd(X,a(d^2-1))),\qquad
 g^3+2g<a(d^2)-a(d^2-1).
\]
The two common divisors have gcd dividing \(g\), and their lcm
divides both terms at the square and its predecessor. In particular
the comparison gives descent to composite \(d\ge26\) if any of the
two gcds is at most \(g^2\), or if the gcd at the square or its
greedy modulus is at most \(g^3+2g\).

### A prime decrease below every short product

Write \(J(x)=a(x)-a(x-1)\). For **all** \(x,y\ge27,\ xy\le n\),
[Track20AllPairs](A211384Track20AllPairs.lean) proves
\[
  J(x)J(y)a(n)\le a(x)a(y)\ \Longrightarrow\ \mathrm{Decrease}(xy).
\]
The decrease has product strictly below \(xy\). For \(d\ge27\),
\(k\ge2,\ d^k\le n\), [Track20GrowthPower](A211384Track20GrowthPower.lean)
gives the analogous conclusion below \(d^k\) from \(J(d)^{k-1}a(n)\le a(d)^k\).
For any nonempty list of integers \(x_i\ge27\) and \(y\ge2\),
[Track20ListGain](A211384Track20ListGain.lean) gives
\[
 a(y)\prod_i a(x_i)<a(y\prod_i x_i)\prod_i J(x_i)
\]
if there is no Decrease at a product **at most** \(y\prod_i x_i\).
The factors may repeat and need not be coprime. The proof uses the
odd member of \(x_i,x_i-1\) and the doubling quotient there.
Turning a prime decrease into an earlier bad step remains open.

### A combined descent test at the least prime decrease

If there is a Decrease below \(n\), take \(p,q,z\) minimizing \(pqz<n\).
Put \(U=Q_p(z), V=Q_q(z)\), \(G=\gcd(U,V)\), \(L=\mathrm{lcm}(U,V)\).
For every \(1<t<z\), [Track20Row](A211384Track20Row.lean) gives
\[
 Q_p(t)Q_q(t)a(t)+(z-t)a(pq)+L a(z)\le UVa(z).
\]
The last term comes from the integral multiple of \(L\) lost at the
decrease. In particular if \(z\ge3,\ G\le a(z)/M(z)\), then
\(Q_p(z-1)Q_q(z-1)<UV\) by [Track20Rise](A211384Track20Rise.lean).

Write \(B_k=a(kz)-a(k(z-1))\). For composite \(z\ge26\),
[Track20Recover](A211384Track20Recover.lean) proves
\[
 V B_p+U B_q\le 2UV\quad\Longrightarrow\quad z\text{ is bad}.
\]
Indeed, comparing the product of the two earlier terms with
\(UVa(z)a(z-1)\) bounds \(UV(a(z)-a(z-1))\) strictly by the
left side. This allows either block to exceed its quotient.
The combined upper bound is still a hypothesis.

### Testing the final increase against both moduli

At a bad \(2d\) with composite \(d\ge26\), take \(A=a(2d-2)\),
\(T=a(2d)-A,\ L=Q_2(d-1),\ J=M(2d-1),\ B=M(2d),\ X=a(d)\).
For every natural \(b\), [Direct24Anchor](A211384Direct24Anchor.lean)
gives \(T\equiv b\bmod D(b)\) for
\(D(b)=\gcd(B,A+b)\gcd(J,A+b-1)\). Hence \(J+1<b+D(b)\)
implies \(T\le b\). [Direct24Scale](A211384Direct24Scale.lean)
also treats rational trial values by clearing denominators.
[Direct24Pair](A211384Direct24Pair.lean) proves descent to \(d\)
whenever
\[
 2L\le J+1<L+D(L),\qquad
 \gcd(X,L/\gcd(L,B/X))\le X/M(d).
\]
It also gives a test with different upper and lower trial values.

### A rise at a double after three times a prime

Suppose \(2d\) is bad, \(2d-1=3q\) with \(q\) prime, and
\(Q_2(d)>Q_2(d-1)\). Then \(Q_3(q)>Q_3(q-1)\), the doubling rise
is at most three, and \(4\nmid a(q)\). If \(a(q)\) is even, the rise
is one and \(q\equiv11\bmod12\). See [Odd24Triple](A211384Odd24Triple.lean)
and [Odd24Cap](A211384Odd24Cap.lean).

[Odd24All](A211384Odd24All.lean) finds a composite
\(1666666<m<q\) such that for every \(2\le k<m/99\) some
\(m<ki\le3(m-1)/2\) has \(Q_k(i)<Q_k(i-1)\).
[Odd24Scale](A211384Odd24Scale.lean) gives a prime \(p\equiv3\bmod4\)
with \(q\le35489p<35490p\le d-2\) and \(1400Q_p(35490)<Q_p(35489)\).
These are adjacent falls. Decrease requires a fall along divisibility.

### Excluding prime power increases at a prime-square predecessor

Let \(2d\) be bad and suppose \(2d-1=p^2,\ a(p^2)=r^k\) with
\(p,r\) prime. Write \(T=a(2d)-a(2d-2),\ L=Q_2(d-1)\). There is no
minimality assumption in the following results.

* **\(T\) cannot be a prime power.** It is divisible by three.
  [Direct25Square](A211384Direct25Square.lean) reduces \(T=3^b\) to
  \(r=2,\ T\in\{3,9\}\). Then \(5\nmid p^2+1\) since \(a(5)=7\)
  and \(7\nmid2^k+1\). Thus \(120\mid p^2-1\) and
  \(64\mid a(p^2-1)\), forcing \(T\ge65\) by
  [Track20NoNine](A211384Track20NoNine.lean).
* If \(L\) is a prime power then \(L\le a(d-1)\), \(T\ne L\)
  and **\(d\) is composite** by [Track20DropOnly](A211384Track20DropOnly.lean).
  Put \(a(p)=r^e,\ k=et+j\) with \(0<j<e\), \(e\) even and \(j\) odd.
  [Track20FloorPower](A211384Track20FloorPower.lean) uses
  \(La(d-1)=r^j(W-1)(W+1)\) where \(W=r^{(k-j)/2}\).
  A prime power dividing the last two factors divides twice one of them.
  If \(d\) were prime the size bound would force \(T=L\).
* For \(r=2\), [Track20ExponentsTwo](A211384Track20ExponentsTwo.lean)
  gives \(j\ge7,\ 126\mid k-j\) since \(1323\mid a(120)\) and two
  has order 126 modulo 1323.

### An exact period for the previous quotient

For \(g=\gcd(j,e)\), [Track20Period](A211384Track20Period.lean) proves
\[
 r^j+1\mid\sum_{i=0}^{t-1}r^{ei}
 \quad\Longleftrightarrow\quad (j/g)(r^g+1)\mid t.
\]
After setting \(R=r^g,\ J=j/g\), divisibility first forces \(J\mid t\).
In a full block, multiplication by \(e/(2g)\) permutes residues
modulo \(J\). The sum of the even powers through \(R^{2J-2}\),
multiplied by \(R+1\), is \(R^J+1\) times a sum congruent to one
modulo \(R+1\).

Whenever \(v\) is odd and \(r^v+1\mid L\), the same test holds with
\(v\) replacing \(j\) on the right by [Track20Subperiod](A211384Track20Subperiod.lean).
In particular \(T=L\) gives
\[
 j\mid k,\qquad 2(r^g+1)\mid k/j-1,\qquad (j/g)(r^g+1)\mid k/e.
\]
For \(r=2\) this forces composite \(k\), \(6\mid k/j-1\),
\(2^j\mid a(d-1)\), \(L\ge129\), and \(3j\le k/e\) by
[Track20ExactTwo](A211384Track20ExactTwo.lean).

Without either square or prime power predecessor hypotheses, suppose
\(2d\) is the least bad index with \(d\ge26\) composite, \(T=L\)
and \(L\) prime. [Direct25Prime](A211384Direct25Prime.lean) gives
\(L=3,\ Q_2(d)=2,\ 3\mid d,\ a(d-1)\equiv7\bmod8\).
[Direct25Power](A211384Direct25Power.lean) gives a sufficient
divisibility test for \(T=3\) using any divisor of \(2d-1\).

### Moving a prime out of the base at the first decrease

Use \(p,q,z,G\) as in the least decrease above. For \(z=rt,\ r>1\),
[Odd25Cube](A211384Odd25Cube.lean) gives
\[
 G Q_r(pqt) Q_r(t)\le (G-1) Q_r(pt) Q_r(qt).
\]
For prime \(r\), if at least one of \(p,r\) is odd, either
\(p,r,qt\) is another first decrease or \(GQ_r(t)\le(G-1)Q_r(pt)\).
Among witnesses at the first product choose one minimizing \(z\).
Then for every prime \(r>q\) dividing \(z\),
[Odd25Strength](A211384Odd25Strength.lean) gives
\(GQ_r(t)Q_q(pt)\le(G-1)Q_r(pt)Q_q(t)\).

### Excluding the two-block case at a prime half-index

Suppose \(2d\) is bad, \(2d-1=p^2\), \(a(p^2)=r^k,\ a(p)=r^e\)
with \(p,r\) prime. **If \(a(d)=a(d-1)+1\), then \(3e<k\).**
Equivalently \(k\le3e\) forces a composite half-index with a gap
of at least two by [Track20BlockThree](A211384Track20BlockThree.lean).
The proof allows arbitrary exponents and does not require minimality.

Write \(H=r^e,\ G=r^{k\bmod e},\ L=Q_2(d-1),\ X=a(d)\).
By [Track20BlockData](A211384Track20BlockData.lean) there are integers
\(B\ge3,\ h\ge0\) with
\[
 a(d-1)=(H-1)B,\quad L(X-a(d-1))=G+1+hX,\quad
 LB=G\sum_{i=0}^{\lfloor k/e\rfloor-1}H^i.
\]
For a unit gap at \(d\), if \(k\le3e\) then \(k/e\) has integer
part two, since \(2e<k\) and \(k\) is odd. For \(h=0\) the
flat quotient test gives \(r+1\mid 2\). For \(h>0\),
\(LB=G(H+1)\) forces \(hB^2<G\). Reducing modulo \(G\) now gives
\(G\mid hB^2-hB-B\), whose right hand side lies strictly between
zero and \(G\) by [Track20ShortBlock](A211384Track20ShortBlock.lean).

### Prime binary exponents restrict every even divisor

Suppose \(n\) is even and bad with \(a(n-1)=2^k\) for prime \(k\).
The checked value at five million forces \(k\ge2048\).
Every divisor of \(2^k+1\) coprime to three is one modulo \(2k\),
and nine does not divide \(2^k+1\). Hence \(Q_m(x)\ge2k+1\)
and \(Q_m(x)\equiv1\bmod 2k\) whenever \(2\mid x,\ m>1,\ mx\mid n\)
by [Track20BitQuotient](A211384Track20BitQuotient.lean).

* For every odd prime \(q\mid n\), the same argument gives
  \(2k\mid a(q)-1,\ 6k\mid a(2q)-3\). Divide the gcd of the two
  differences by its gcd with \(10!\). The result still contains \(k\).
  [Track20BitScan](A211384Track20BitScan.lean) checks the resulting
  test on the greedy table. Thus **all odd prime factors exceed 8001**
  and \(n/2\) is prime or exceeds \(8001^2\)
  by [Track20BitRough](A211384Track20BitRough.lean).
* If \(n=2d,\ n-1=p^2\) with \(d,p\) prime, then
  \(k\mid a(d-1),\ a(d)<Q_2(d-1)\). Writing \(j=k\bmod e\) for
  \(a(p)=2^e\), Fermat gives \(k\mid 2^{(j-1)/2}\pm1\)
  by [Track20PrimeSquareOrder](A211384Track20PrimeSquareOrder.lean).
  Since \(126\mid k-j\), the short factorizations in
  [Track20BitParts](A211384Track20BitParts.lean) force **\(j\ge67\)**,
  so \(a(2d)-a(2d-2)\ge2^{67}+1\)
  by [Track20BitJump](A211384Track20BitJump.lean).

### An exact common factor and two simultaneous gap bounds

Keep \(2d-1=p^2,\ a(p^2)=r^k,\ a(p)=r^e\) with \(p,r\) prime
and \(2d\) bad. Write \(t=\lfloor k/e\rfloor,\ j=k\bmod e,\)
\(u=\gcd(j,et),\ g=\gcd(u,e)\), and \(P=a(p^2-1)/a(p-1)\).
[Track20BlockFactor](A211384Track20BlockFactor.lean) proves
\[
 (r^g+1)\gcd(P,a(2d))=(r^u+1)\gcd(r^g+1,t/(u/g)).
\]
Indeed \(P=r^j\sum_{i<t}r^{ei}\) and \(a(2d)=P(r^e-1)+r^j+1\).
The common factor is the gcd of the sum and \(r^j+1\).
[Track20BlockExact](A211384Track20BlockExact.lean) first replaces
\(j\) by \(u\), then groups the sum into periods of length \(u/g\).

* For prime \(k\) the common factor is exactly \(\gcd(r+1,t)\).
  It is a multiple of \(\gcd(Q_2(d-1),Q_2(d))\) by
  [Track20BlockPrime](A211384Track20BlockPrime.lean).
* If \(t\) is a power of two, \(\gcd(Q_2(d-1),Q_2(d))\mid t\).
  For \(r=2\) this gives **coprime quotients and a strict drop** by
  [Track20BlockStrict](A211384Track20BlockStrict.lean), even at
  composite \(d\) and composite \(k\).
* For \(D=a(p+1)-a(p)\), [Track20BlockSuccessor](A211384Track20BlockSuccessor.lean)
  gives \(a(p+1)\mid D(D^t-(-1)^t)\). In particular
  \(a(p)\le D^{t+1}\le M(p+1)^{t+1}\) for every \(t\).

Suppose \(t=2\) and \(Q_2(d)<Q_2(d-1)\). Write \(Y=a(d)-a(d-1)\),
\(B=a(d-1)/a(p-1),\ G=r^j,\ W=r^{e-j},\ A=\gcd(B,G)\).
[Track20ShortControl](A211384Track20ShortControl.lean) proves
\[
 B<2Y^2,\qquad 2Y\le B\ \Longrightarrow\
       AW<B/A<Y,\quad WB<Y^2,\quad B^2<GY.
\]
For the second case, [Track20ShortGap](A211384Track20ShortGap.lean)
constructs positive integers \(F,C\) with \(C<Y\),
\(B=FW+Y+C,\ F+hB^2=GY,\ GC+B(1+hY)=hB^2\), where
\(h=Q_2(d-1)-Q_2(d)\). Since \(B\mid GC\), one has \(B/A\mid C\).
If \(G\mid A^2\) then \(G\mid F\), contradicting \(F<B<G\).
The prime power structure therefore forces \(A^2\mid G\) and
\(A^2\mid F\), giving the strict lower bound on \(B/A\).

For \(r=2,\ t=2\) the drop is automatic. Also \(64\mid A\)
because \(60\mid d-1\). Then \(Y\ge129,\ 4Y^2>p+1\), and
\(B/A\) is an odd divisor of \(2^e+1\) strictly less than \(Y\).
[Track20ShortModuli](A211384Track20ShortModuli.lean) combines
\(M(p+1)^3>a(p)\) with all the resulting lower bounds on \(M(d)\).

### Two-sided growth tests at the first prime decrease

Use \(p,q,z,U,V,G\) from the least decrease above. Let \(X=a(z)\),
\(Y=a(z-1)\), \(D=UV-Q_{pq}(z)\), \(d_p=U-Q_p(qz)\) and \(d_q=V-Q_q(pz)\).
Thus \(D=d_pV=d_qU\). For \(z\ge26\) composite, the improved test in
[Track20FirstFull](A211384Track20FirstFull.lean) gives descent to \(z\) if
\[
 (VB_p+UB_q)X<2UVX+B_pB_q+(DX+B_{pq})Y.
\]
In particular \(VB_p+UB_q\le2UV+DY\) suffices. Independently,
[Track20FirstAsym](A211384Track20FirstAsym.lean) needs only
\(B_p\le d_p X,\ B_q<Y+2V\). For \(G\le X/M(z)\),
[Track20FirstStep](A211384Track20FirstStep.lean) allows
\(B_p<Y+2U,\ B_q<Y+2V\).

There are restrictions on both sides of the index \(pz\).

* For \(1<t,\ 0<m,\ mt<pz\) with \(m\) or \(q\) odd,
  \(a(mt)\ge Q_p(qz)X\) forces \(Q_q(t)<V\)
  by [Track20FirstWindow](A211384Track20FirstWindow.lean).
* For any \(x>1,\ k>0\), put \(c=1\) for odd \(k\) and \(c=2\)
  for even \(k\). [Track20FirstRecord](A211384Track20FirstRecord.lean)
  proves \(Q_k(x)<Q_p(qz)\) throughout \(k(qz+cx)\le pqz\).
  The proof rounds \(qz/x\) up, to an odd multiplier if needed,
  and uses the absence of any earlier decrease.
* For \(3\le p\le q\), \(x=\lceil pz/(p-2)\rceil\) gives
  \(GX<(G-1)a(x)\) by [Track20FirstUniversal](A211384Track20FirstUniversal.lean).
  If \(p,q>z+1\), the same inequality holds at \(x=z+2\) by
  [Track20FirstTwo](A211384Track20FirstTwo.lean).
* If \(p\ge2(z+1),\ q>z+1\), write \(Z=a(z+1)\).
  [Track20FirstBoth](A211384Track20FirstBoth.lean) proves
  \((d_p+1)Z<U(Z-X)\) and \((d_q+1)Z<V(Z-X)\).
  For example at a prime \(z+1\) this requires
  \(U>(d_p+1)Z,\ V>(d_q+1)Z\).

The bounds do not yet force the earlier blocks to be small.

### A lower bound on the base and no decrease through five million

[Track20FirstProduct](A211384Track20FirstProduct.lean) proves
**there is no mixed or odd prime decrease at a product up to five million**.
In fact, for \(x,y>0,\ z>1,\ xyz\le5000000\), if at least one of
\(x,y\) is odd then
\[
 a(xz)a(yz)\le a(xyz)a(z).
\]
Both being even would allow \(x=y=2,\ z=3\), where the two sides are
144 and 96. The new bound concerns increases along divisibility.
Adjacent quotients can decrease.

For any Decrease, [Track20FirstMinimum](A211384Track20FirstMinimum.lean)
gives a witness at the **first product** with \(z\ge8645\).
If both its primes are odd then \(z\ge10990\).
The proof first orders \(p\le q\).

* At \(p=2,\ z\le8644\), a decrease requires \(Q_2(qz)<2^{36}\).
  [Track20FirstEnd](A211384Track20FirstEnd.lean) transfers it to a
  first decrease at the same product with base at least 12000.
  Indeed \(qz>2500000\). If deleting any odd prime leaves a base
  below 12000, the modulus bounds used to propagate the doubling
  estimate still apply at \(qz\), contradicting the decrease.
  Otherwise delete such a prime and use the doubling estimate at
  the resulting proper divisor.
* At \(p=3,\ z\le37939\) the analogous transfer gives a base
  at least 48000. At \(p=5\) one already has \(z\ge14196\).
  See [Track20FirstFloor](A211384Track20FirstFloor.lean).
* At \(p\ge7\) a finite square bound gives \(qz>180599\).
  If \(z\le10989\) then \(q\ge17\). Choose \(i\) odd and \(y\)
  with \(2i\ge q,\ 6y\ge p,\ 6iy<pq\). Comparing the two rows
  at \(6z\) gives
  \(2^{128}a(z)\le Q_3(2iz)a(z)<a(6z)\),
  contradicting the finite upper bound.
  See [Track20FirstLarge](A211384Track20FirstLarge.lean).

Finally [Track20FirstOuter](A211384Track20FirstOuter.lean) checks
interval endpoints against the verified sequence checkpoints.
For \(p=2,3,5\) the certificates compare \(Q_p(z)\) with **every**
\(Q_p(y)\) for \(\max(p,3)z\le y\le5000000/p\) in the remaining
base range. For \(p\ge7\) it suffices to check \(a(y)^2\le a(7y)\)
through \(y=714285\), then take \(y=qz\). The argument leaves
open both the existence of a larger decrease and descent from it.

### A lower bound on the earlier greedy modulus for two complete blocks

Suppose \(2d\) is bad, \(2d-1=p^2\) for prime \(p\),
\(a(p^2)=2^k,\ a(p)=2^e\), and \(\lfloor k/e\rfloor=2\).
Put \(j=k-2e,\ G=2^j,\ W=2^{e-j},\ B=a(d-1)/a(p-1)\),
\(Y=a(d)-a(d-1),\ D=a(p+1)-a(p),\ A=\gcd(B,G)\).
There is no minimality hypothesis.

* With \(h=Q_2(d-1)-Q_2(d)>0\), the positive integer \(F=GY-hB^2\)
  satisfies \(F a(d)=B^2+G(B-Y)^2\). In particular \(B^2<GY\).
* The theorem `short_binary_separation` gives \(126\mid e\).
  If \(Y<B\), then \(G>28 A^2 W,\ G>1024 W^2\) and \(3k\ge8e+15\).
  For every positive integer \(r\) with \(Y\le rB\) we have
  \(W^2<2r^{10}G\), including when \(Y\ge B\).
* In particular, for any nonnegative integer \(\ell\) with
  \(3k+10\ell+1\le8e\), `modulus_exponent` gives
  \(M(d)\ge Y>2^\ell B\) and \(2M(d)>2^\ell(p+1)\).
* Independently, `short_joint` gives \(a(p+1)\mid A(D^2-1)\) and
  \(a(p+1)\mid (D+1)B\), and \(2^e<YD^2\le M(d)M(p+1)^2\).

These are necessary conditions. The recurrence still permits a large upper
bound for the jump at a composite \(d\).

### Sharper exponent and modulus tests using the preceding multiple of \(p\)

Retain the two-block binary hypotheses and write \(p=2q+1,\ R=Q_2(q)\).
[Track20HalfRow](A211384Track20HalfRow.lean) uses
\(pq<d-1\) and \(a(p)a(q)\mid a(pq)\) to give \(a(q)<B\) and
\(a(p)\le RB\). Thus [Track20HalfCost](A211384Track20HalfCost.lean) gives
\[
 WB<RY,\qquad 2^{2e-j}<R^2Y\le R^2 M(d).
\]
If \(Y\le B\) this forces \(W<R\). If \(d=s^2\) with \(s\) prime,
then \(M(d)\le a(s)<a(p)\), hence \(W<R^2\). In particular
\(R\le2^\ell\) forces \(3e<k+2\ell\) in this case.

For \(Y<B\), [Track20FifthExponent](A211384Track20FifthExponent.lean)
improves the exponent restriction to
\[
 2^{19} W^5<G^2,\qquad 5e+21\le7j,\qquad 19e+21\le7k.
\]
Put \(b=B/A,\ U=G/A^2,\ S=A^2 W,\ f=F/A^2,\ m=hf\) and
\(c=(B-Y-FW)/b\). These are positive integers in this case.
[Track20FifthMod](A211384Track20FifthMod.lean) gives
\(AU\mid (mS-1)^2+c^2(m+U)\). For \(S\le U\) this yields
\(\min(S^2,U)\mid c^4m+c^2+2S\). For \(U\le S\), write
\(1+c^2m=Uv,\ S=Ut\) and use \(\min(A,U,t)\mid mv-1\).
The size estimates are \(4c<A,\ 7\le m,\ 4mW<U\).

### Locating the first crossing after an earlier multiple

For a first decrease at \(pqz\), put \(U=Q_p(z)\). For each
\(0<m<q\) with \(p\) or \(m\) odd, let \(d\) be the first index
after \(mz\) with \(Q_p(d)<U\). [Track20FirstCrossLast](A211384Track20FirstCrossLast.lean)
gives \(d\le qz,\ a(d)+p\le UJ(d)\) for the greedy increment \(J(d)\).
Whenever \(0<k,\ pk\le m\) and \(p\) or \(k\) is odd, this forces
\(a(kz)<J(d)\le M(d)\) and \(d\) composite.

* For odd \(p<q\) and \(m=q-1\), a prime power \(d=r^{i+1}\)
  requires \(r\lfloor(q-1)/p\rfloor<q,\ r<2p,\ Q_r(r^i)<U\).
  For \(p=2,\ q\ge13,\ m=q-2\), a prime power forces \(r=2\)
  and \(Q_2(d/2)<U\) by [Track20FirstCrossBinary](A211384Track20FirstCrossBinary.lean).
* Maximize \(z\) among witnesses at this product with \(p\) fixed.
  For \(m=1\), each factorization \(d=rt\) with \(r\) prime and
  \(p\) or \(r\) odd has \(t<z\) or \((r,t)=(q,z)\).
  If \(p\le q\) and \(d\ge z^2\), then odd \(p\) requires \(d\)
  prime below \(pz\). For \(p=2\), [Track20FirstCrossShape](A211384Track20FirstCrossShape.lean)
  forces \(d=2^i r\) with \(r\) an odd prime, \(2\le 2^i\le z\),
  and \(r=q\) in case of equality.

A unit step at an earlier composite index still requires a separate argument.

### A six-figure lower bound for the base at the first product

[Track20LargerAll](A211384Track20LargerAll.lean) proves that if a
Decrease occurs below \(N\), then the **first product** has a witness
with \(z\ge105105\). For this witness two odd primes require
\(z\ge120890\), and two primes at least five require \(z\ge142643\).
The first two bounds use a choice of witness. The last applies to
every first pair with \(5\le p\le q\).

* Before the first product, \(Q_2(n)\ge2^{122}\) at \(n\ge120000\)
  and \(Q_3(n)\ge2^{220}\) at \(n\ge150000\), where the product
  being tested is \(2n\) or \(3n\). In each case the first failure
  of the lower bound \(C\) needs \(a(n)<CM(n)\) by the greedy rule.
  [Track20LargerMod](A211384Track20LargerMod.lean) and
  [Track20LargerTriMod](A211384Track20LargerTriMod.lean) show that
  such a failure beyond the finite seed forces a large cofactor \(n/r\)
  with \(r\) prime, odd for the binary test. This would give a decrease
  at the product being tested. At the first product itself it gives
  a new witness. Finite upper bounds on the starting quotients for
  \(z\le105104\) and \(z\le120889\) finish the argument.
* The cofactor proofs use the product of the distinct primes dividing
  \(n\). For tripling, if every cofactor is too small, the least prime
  is at least 13. Four remaining primes would have product at least
  \(17\cdot19\cdot23^2>150000\). Thus \(M(n)\le a(150000)^4\),
  too small for \(a(3n)<2^{440}M(n)\).
  For doubling and \(n=2m\), the small odd-prime cofactors would give
  \(M(n)\le 2^{392}a(m)\), contradicting \(2^{637}a(m)<a(4m)\).
  The latter follows by rounding an earlier tripling estimate.
* [Track20LargerOdd](A211384Track20LargerOdd.lean) compares
  \(Q_4(m)\ge2^{637}\) for \(m\ge714286,\ 4m\) at or before the first
  product with \(Q_8(z)\le2^{637}\) up to \(z=142642\).
  For \(p\ge11\), an odd \(i\) and a positive \(y\) with
  \(q\le2i,\ p\le8y,\ 8iy<pq\) allow the comparison at \(m=2iz\).
  For 5 and 7 the comparison is direct at \(m=qz\).

Independently, [Track20FirstCrossComplete](A211384Track20FirstCrossComplete.lean)
shows that for a maximal binary base \(z\le2500000\) the first crossing
after \(z\) occurs strictly before \(z^2\). The proof bounds fourfold
growth there using tripling at smaller arguments and the forced form
of a crossing at or above \(z^2\). These results still allow a first
decrease at a larger product.

### A cubic restriction in the binary two-block case

Under the preceding hypotheses on \(p^2=2d-1,\ a(p)=2^e,\ a(p^2)=2^k\)
and \(\lfloor k/e\rfloor=2\) at a bad double, put \(j=k-2e\),
\(G=2^j,\ W=2^{e-j},\ B=a(d-1)/a(p-1),\ Y=a(d)-a(d-1)\).
[Track20CubicExponent](A211384Track20CubicExponent.lean) proves
\[
 Y<B\quad\Longrightarrow\quad W^3<G,\quad 3e<4j,\quad 11e<4k .
\]
For **every** positive integer \(r\), \(Y\le rB\) implies
\(W^3<(4r^3)^7G\). Thus \(4k+14+21\ell\le11e\) forces
\(2^\ell B<Y\le M(d)\) and \(2^\ell(p+1)<2M(d)\).
This is still compatible with larger jumps at composite half-indices.

The two signs in [Track20EighthData](A211384Track20EighthData.lean)
allow the same identity to be used below and above \(B\).
In the case \(A^2\mid G\), write \(A=\gcd(B,G),\ U=G/A^2,\ S=A^2W\).
The normalized equality is
\[
 (mS-1)^2+c^2(m+U)=\sigma AUc(mS-1-Uc^2),\qquad \sigma\in\{1,-1\}.
\]
It gives an eighth-power bound in
[Track20EighthExponent](A211384Track20EighthExponent.lean).
For the cubic version use \(R=1\) below \(B\) and \(R=4r^3\) in
the upper range. When \(S=UV\) the nonzero integer
\((mV)^2-\sigma Ac(mV-c^2)\) is a multiple of \(\min(A,V^2)\),
giving \(U\min(A,V^2)<R^2A^2\) in the critical range.
When \(U=SV\), parity makes \(\sigma AVc(m-Vc^2)-m^2\) nonzero.
This yields \(W<R^2V\), and a second congruence controls \(V\).
The resulting bound is \(W^3<R^7G\).

### Removing factors from an aligned prime gap

Let \(n=(l+1)p,\ n-1=lq\) be an aligned bad step, with \(p<q\)
odd primes and \(Q_{l+1}(p)=V+1,\ Q_l(q)=V\). Write \(t=q-p\).
Suppose there is no earlier Decrease. For every \(t=ud\), with
\(u\) odd and **every prime factor of \(u\) dividing \(l+1\)**,
[Track20WidthKeep](A211384Track20WidthKeep.lean) proves
\[
 d\ge105105,\quad 2^{122}\le Q_2(d)=Q_2(t)\le V,\quad
 Q_l(d)=Q_l((l+1)d)=V,\qquad Q_{l+1}(d)=V+1.
\]
In fact \(Q_r(d)=Q_r(t)\) for every \(r\mid l\) or \(r\mid l+1\).
Thus \(a(ld)+a(d)=a((l+1)d)\) even after removing **all**
multiplicities of the specified odd primes. The case \(u=1\)
improves the original lower bound on \(t\) from 6000 to 105105.

For a single deletion \(t=rd,\ r\mid l+1\) odd,
[Track20WidthStrip](A211384Track20WidthStrip.lean) uses
\[
 Q_r(ld)\le Q_r(lrd)=Q_r(rd)\le Q_r((l+1)d).
\]
The two consecutive quotients at \(rd\) force equality and the
same quotients at \(d\). The third equality, at \((l+1)d\),
then follows by monotonicity along multiples, allowing iteration.
When instead \(r\mid l\) is odd, [Track20WidthBoth](A211384Track20WidthBoth.lean)
gives \(Q_r(ld)=Q_r(rd)\). Either the two consecutive quotients
persist or \(Q_r((l+1)d)<Q_r(rd)\).
At the original width, [Track20WidthDivisor](A211384Track20WidthDivisor.lean)
also bounds the common factors of interior terms and the two endpoints.

### Localizing a decrease using only the prime gap and the larger prime

For **every** aligned bad step with \(q\le2500001,\ q-p\le105104\),
[Track20WidthCut](A211384Track20WidthCut.lean) finds primes \(r,s\)
and \(x,y\) with \(rx\mid l,\ sy\mid l+1\) such that
\[
 z=(q-p)xy,\qquad Q_r(sz)<Q_r(z).
\]
The proof requires neither minimality nor any prior quotient assumptions.
In particular \(rsz\mid n-l-1\). If there were no such local decrease,
[Track20WidthLocal](A211384Track20WidthLocal.lean) would give
\(Q_2(w)=Q_2(q-p)\) with \(w=p-1\) or \(q-1\), \(3(q-p)\le w\).
Finite lower bounds on \(Q_2(w)\) first force \(q-p\ge8645\) and
then \(w\ge120000\), where the binary threshold gives a contradiction.

In the no-Decrease case, [Track20WidthSide](A211384Track20WidthSide.lean)
also shows that the reduced width \(d\) above has
\(Q_2(sd)=Q_2(d)=Q_2(q-p)\) for every divisor \(s\) of the odd
member of \(l,l+1\). A decrease alone still does not give descent.

### Localizing the decrease with no bound on the prime gap

[Track21Scale](A211384Track21Scale.lean) removes the condition
\(q-p\le105104\). **Every aligned bad step with \(q\le2500001\)**
has a decrease local to \(l,l+1,q-p\). In the absence of one,
the earlier local argument gives \(t=q-p\ge8645\) and
\(Q_2(w)=Q_2(t)\) with \(3t\le w\le q-1\).
[Track21Strict](A211384Track21Strict.lean) proves \(Q_2(t)<Q_2(w)\)
for all \(8645\le t,\ 3t\le w\le2500000\) using 164 endpoint
comparisons. For indices above 2500000 the lower bound rounds down
to a verified multiple of 500.

For arbitrary \(q\), suppose there is no earlier Decrease. Write
\(t=ud\) as in the factor removal result. Every prime \(s\)
dividing the odd member of \(l,l+1\) satisfies
\(sd>2500000\) and \(Q_2(sd)=Q_2(t)\).
These implications alone do not produce a smaller bad step.

### Excluding all aligned steps through the full larger-prime table

[Track21Exclude](A211384Track21Exclude.lean) proves that **any aligned
bad step has \(q>5000001,\ p>3333334,\ n>10000003\)**. This holds whether
or not any earlier quotient decreases. There is no minimality assumption.

Writing \(G=a(q)-a(p)\), one has \(VG=a(p-1)\), \(2\le V<a(p)\).
[Track21Size](A211384Track21Size.lean) uses the prime increments to obtain
\[
 a(n-1)<a(q-1)^2,\qquad a(q-1)<2a(p-1).
\]
The first forces \(q-1\ge1165710\) by comparison with \(a(5000000)\).
If \(q\le5000001\), [Track21Cofactor](A211384Track21Cofactor.lean)
then forces \(l\le7\). For each upper endpoint \(u\) of the four
successive ranges for \(q-1\), the lcm of terms at selected divisors
of \(m\) proves \(a(u)^2<a(m)\).

| \(u\) | \(m\) |
| ---: | ---: |
| 2000000 | 8883000 |
| 2750000 | 13860000 |
| 3800000 | 18837000 |
| 5000000 | 30030000 |

In each range \(8q\ge m\) and \(lq=n-1<m\). Hence
\(8(p-1)\le7(q-1)\), so [Track21Span](A211384Track21Span.lean)
gives \(2a(p-1)\le a(q-1)\), contradicting the second inequality.
This extends the exclusion for aligned steps only.

### Exact common factors at the first quotient decrease

For primes \(p,q\), let \(L_z=\operatorname{lcm}(a(pz),a(qz))\),
\(G_z=\gcd(Q_p(z),Q_q(z))\), \(H_z=\gcd(Q_p(qz),Q_q(pz))\),
and \(D(x,y)=x/\gcd(x,y)\). Write
\[
 C_z=\operatorname{lcm}_{t\mid z,\ t<z} D(a(pqt),L_z),\qquad R_z=a(pqz)/M(pqz).
\]
[Track21GcdCore](A211384Track21GcdCore.lean) and
[Track21GcdJoint](A211384Track21GcdJoint.lean) prove
\(M(pqz)=L_z C_z\) and \(Q_p(qz)<Q_p(z)\iff C_z R_z<G_z\)
for every \(z>0\), including repeated primes. In fact \(H_z=C_z R_z\).

At a first decrease, every earlier \(0<t<z\) has \(G_t\le H_t\).
For \(z=rt,\ r>1\), put \(A=a(pt), B=a(qt)\),
\(g=\gcd(Q_r(pt),Q_q(pt))\), \(h=\gcd(Q_r(qt),Q_p(qt))\) and
\[
 S_r=\operatorname{lcm}\big(D(g,D(B,A)),D(h,D(A,B))\big).
\]
[Track21GcdExact](A211384Track21GcdExact.lean) proves that
\(S_r\mid H_t\), \(H_t/S_r\mid C_z\), and **all these ratios
together have lcm exactly \(C_z\)**. The key identity is
\(\gcd(a(pqt),L_z)=\operatorname{lcm}(gA,hB)=L_t S_r\).
Thus every deletion satisfies \(G_t\le H_t<S_r G_z\).
This still allows \(G_z\) to be large.

### Quotient decreases through product ten million

[Far](A211384Track21Far.lean) proves that for primes p≤q with q odd
and z>1, a decrease Q_p(qz)<Q_p(z) requires **qz>5000000**.
This applies even when the original product exceeds ten million.
For p=2,3,5, the [interval comparisons](A211384Track21Compare.lean)
bound the quotients directly. For p≥7 we use a(qz)²<a(pqz) on the
remaining range. Lower bounds use lcms of terms at certified divisors.

By symmetry this rules out all such decreases with pqz≤10000000.
Consequently a(xz)a(yz)≤a(xyz)a(z) when x,y are positive, at least
one is odd, z>1 and xyz≤10000000. The five-million bound on the
original unit-step conjecture is unchanged.

### First crossing for a doubling quotient

Choose z maximal with the first product 2qz and first prime 2. Let d
be the first index after z with \(Q_2(d)<C=Q_2(z)\).
[CrossPrice](A211384Track21CrossPrice.lean) gives
\(2^{36}a(x)<M(d)\) whenever \(4\max(x,z)\le d\), by using two
doublings before the crossing. This excludes odd semiprimes in that
range. [CrossOdd](A211384Track21CrossOdd.lean) gives **\(d^2\le z^3\)**
for every odd d.

If \(d=bu\ge 2z\), with b a positive power of two and u odd,
[CrossEven](A211384Track21CrossEven.lean) leaves two possibilities.

* u is prime and \(b\le z\), with \(u=q\) if \(b=z\).
* \(bd\le z^2\), and either \(bd^2\le z^3\) or \(u=rt\) for odd
  primes \(r\le t\) with \(bt\le z\).

For \(d=2r\) with r prime and \(4z<r\),
[CrossPrime](A211384Track21CrossPrime.lean) gives
\(C+2\le Q_2(r)<3C\). If \(2r-1\) is also prime,
[CrossTwin](A211384Track21CrossTwin.lean) forces
\(Q_2(r)=Q_2(r-1)+2\le 2C\) and
\(Q_2(2r-2)=Q_2(2r-1)=Q_2(2r)+1=C\).

### The first decrease at the common predecessor of an aligned step

Let \(t=q-p,\ u=l(l+1)t,\ a(q)-a(p)=B a(t)\). At any aligned step
write \(l=rx,\ l+1=sy,\ z=xyt\), with r and s prime. Then
[the exact formula](A211384Track21GcdAligned.lean) gives
\[
 a(u)=M(u)=\operatorname{lcm}(a(rz),a(sz)),\qquad
 Q_r(z)=\gcd(Q_r(z),Q_s(z))Q_r(sz).
\]
Indeed the two upper quotients divide V and V+1 respectively.
Any strict drop here loses at least a factor of two.

If there is no decrease strictly below u,
[every such gcd is at least B](A211384Track21GcdUniversal.lean).
In particular if \(B>1\) every pair witnesses a first decrease.
[GcdBinary](A211384Track21GcdBinary.lean) proves in that case
\(l=r'2^k\) for odd \(r'\) and \(k>0\), with
\(B Q_{2^k}(2^k t)\le Q_{2^k}(t)\).
This last comparison involves two even multipliers, outside the
definition of Decrease. For odd l it follows that \(B=1\).

### Descent from the terms before the last rounding

At the first decrease with product pqz, suppose z is composite and
\(z\ge26\). For each \(r=p,q\) put
\[
 K=M(rz)/a(z),\quad P=Q_r(z-1),\quad e=P\bmod K,\quad
 A=P-e,\quad I=a(rz-1)-a(r(z-1)).
\]
[Grid](A211384Track21Grid.lean) proves that a rise \(P<Q_r(z)\)
forces \(A(a(z)-a(z-1))\le I+e\,a(z-1)\). Indeed both A and
\(Q_r(z)\) are multiples of K. The greedy rule puts \(A a(z)\)
at or below the term immediately before the last rounding.

[Narrow](A211384Track21Narrow.lean) gives **Bad z** and hence a
strictly smaller counterexample under either of these tests.

* \(\gcd(Q_p(z),Q_q(z))\le a(z)/M(z)\) and
  \(I+e\,a(z-1)<2A\) for each r.
* \(a(pz)-a(p(z-1))\le (Q_p(z)-Q_p(qz))a(z)\)
  and \(I+e\,a(z-1)<2A\) for r=q.

The upper bounds on I remain hypotheses. They leave the final greedy jump unrestricted.

### Divisibility of the gap by the upper cofactor and a smaller bad step

At an aligned bad step suppose there is no earlier Decrease, and
write \(k=l+1\) with k odd. [Interior](A211384Track21Interior.lean)
transfers the quotient across **every** index of the shortened
interval. In particular, if \(q-p=kd\), then
\(Q_k(i)=V+1\) for \(ld\le i\le kd\).

* [InteriorStep](A211384Track21InteriorStep.lean) proves that
  **\(k(ld+1)\) is a strictly smaller bad step** whenever \(ld+1\)
  and \(kd+1\) are prime. For the second prime it suffices that
  \((V-1)(a(kd+1)-a(kd))\le a(kd)\). In fact this forces the step
  at \(kd+1\) to be one. The argument compares \(k(ld+1)\) with its
  immediate predecessor \(l(kd+1)\).
* [InteriorCube](A211384Track21InteriorCube.lean) proves
  **\(k^3\nmid q-p\)**. More generally if \(q-p=ksd\) and every
  prime dividing s divides k, then \(s\le4l\). Rounding up to
  a multiple in the shortened interval yields \(Q_k(x)\le V+1\)
  for every \(1<x\le sd\). If \(s>4l\), for odd j from \(2l+1\)
  to \(4l+1\) this gives
  \(V(a((j+2)d)-a(jd))<a(jd)\) since \(l(j+2)<kj\).
  [Summation](A211384Track21InteriorSum.lean) contradicts
  \(a((4l+3)d)>2a((2l+1)d)\), using \(2(l+1)\le V\).

### Where the first crossing can end

For the first product pqz, maximize z with p fixed. Let d be the
first index after z where \(Q_p(d)<C=Q_p(z)\).
[CrossSmall](A211384Track21CrossSmall.lean) proves \(d^2\le z^3\)
whenever \(3\le p\le181,\ p\le q\). This uses \(a(x)<M(d)\)
for all \(z\le x\) with \(px\le d\) and a product comparison to
exclude semiprimes. For \(p=2,\ z=2^i\), maximality is automatic
and [CrossDyadic](A211384Track21CrossDyadic.lean) gives \(i\ge17\)
regardless of d.

Write \(\Delta=C-Q_p(d)\) and \(D=a(d)/M(d)\).
[CrossLoss](A211384Track21CrossLoss.lean) gives \(\Delta D<C\).
When \(p=2,\ d\ge2z\), we have \(\Delta\le2\) at twice a prime
and \(\Delta=1\) at four times a prime.

If \(d=qz\), then \(C\le\Delta\gcd(C,Q_q(z))\), so
\(D<\gcd(C,Q_q(z))\). In the binary case \(p=2,\ z=2^{i+1}\),
put \(B=Q_2(2^i)\) and \(G=\gcd(B,Q_q(2^i))\).
[CrossShared](A211384Track21CrossShared.lean) proves
\(Q_q(z)=D(Q_q(2^i)/G)\), and \(Q_q(2^i)/G\) shares a nontrivial
factor with C while being coprime to \(B/G\).

### A square exclusion and the odd index just after the gap

[InteriorSquare](A211384Track21InteriorSquare.lean) strengthens the
cube exclusion. Suppose \(k=l+1\) is odd, with \(q-p=k^2d\).
Then **there is an earlier Decrease**, with no size cutoff.
Otherwise \(Q_k(d)=Q_k(kd)=Q_k(k^2d)=V+1\).
Since \(Q_2(d)\ge3\) divides \(Q_l(d)=V\) and \(Q_{l+2}(d)\),
the latter is at least \(V+3\). For the odd integer \(j=k(k+1)+1\)
we have \(lj=k^3-1\). Comparing the terms at \(k(k+1)d,jd,ljd\)
forces \(a(k^3d)>(V+1)^3a(d)\), a contradiction.

Now suppose \(t=q-p,\ a(q)-a(p)=B a(t)\) with \(B>1\) and
there is no decrease strictly below \(l(l+1)t\).
[GcdInner](A211384Track21GcdInner.lean) proves
\(B a(t)<a(t+d)\) whenever \(t\le(l-1)d\).
Thus if \(t<l\) we must have
\[
 5000000<t+1,\qquad a(t+1)=M(t+1)>B a(t).
\]
The odd index \(t+1\) can be neither a prime power nor a semiprime
by [GcdOddNext](A211384Track21GcdOddNext.lean). The finite input is
[the bound](A211384Track21GcdOddMarks.lean) \(2a(i)\le3a(i-1)\)
at every odd \(3\le i\le5000000\).

### Testing the final quotient at two neighboring indices

At the first product pqz choose z maximal with p fixed. Let d be the
**first index after z with \(Q_p(d)\le Q_p(qz)\)**, allowing the
quotient to have fallen and recovered before d.
[Floor](A211384Track21Floor.lean) proves
\(a(x)<a(d)-a(d-1)\) whenever \(z\le x,\ px\le d\).
Every prime factor r of d with r or p odd leaves a cofactor less
than z, except at \(d=qz,\ r=q\). If \(z=rt,\ 1<r<q\) and p or r is odd,
[FloorBound](A211384Track21FloorBound.lean) gives \(d\le qt<qz\).

Suppose also z is prime, \(p\le944,\ 2p<q\). Then
[ThreeScale](A211384Track21ThreeScale.lean) gives
\(a(pz)a(q)\le a(qz)\), so [ThreeBefore](A211384Track21ThreeBefore.lean)
gives \(Q_p(qz-1)\le Q_p(qz)\). These two facts hold without maximality.

If \(mt\) equals **either \(qz\) or \(qz-1\)** and \(kz<t\), with
\(k>0\) and either p odd or m and k both odd, then
[FloorPair](A211384Track21FloorPair.lean) proves
\[
 (Q_p(z)-Q_p(qz))a(t)<Q_p(z)(a(t)-a(kz)).
\]
For \(t=kz+1\) it follows that \(a(t)/M(t)<\gcd(Q_p(z),Q_q(z))\).

### Simultaneous falls at aligned steps and one-step costs

Write t = q−p, k = l+1 and u = lkt. With the aligned grid multiplier B
and no Decrease strictly before u, every odd r > 1 with rx = l gives

    B Q_x(q−2) ≤ Q_x(t) ≤ Q_x(q−1),    B a(x(q−2)) < a(x(q−1)).

If r, s are primes, r odd and rsy = l, put z = y(q−1). Then
B Q_r(sz) ≤ Q_r(z), giving a First witness at u whenever B > 1.

With no Decrease before n itself, k odd and t = kd, the two adjacent
rows at ld and kd force Q_{k+1}(ld) = V+2 and
Q_{k²−1}(d) = V(V+2). Of l and l+2 the member y divisible by four
has Q₂(yd) < Q₂(d). Some doubling along d, 2d, 4d, ... up to the
binary part of y times d must decrease. A pure doubling pair is
excluded by the definition of Decrease, so this case remains open.

For First p q z with z prime, p ≤ 944 and 2p < q, suppose
m(iz+1) = qz−1 with i positive, and either p odd or both m and i odd.
The index iz+1 cannot be prime if i ≥ p. If iz+1 is a product of two
primes and one factor v is at least 120000, then the common quotient
factor G must exceed 2^120, by Q₂(v) < 4G.

### The binary part, constant intervals and simultaneous rises

For an aligned step with no Decrease before n, put k = l+1 and t = q−p.
If t = sd with s odd supported on primes dividing k, every divisor r ≥ 3
of the odd member of l,k now satisfies rd > 5000000. For every c dividing
l, Q_c(i) = Q_c(d) from p−1+d to q−1 inclusive.

For k odd and t = kd, take the member of l,l+2 divisible by four and
write it as 2^i u with u odd. [CoreFar](A211384Track21CoreFar.lean)
proves 2^i d > 5000000 and Q₂(2^i d) < Q₂(d) regardless of u.

Under the weaker assumption of no Decrease strictly before lkt, if
B > 1 and t > l, then for each odd r > 1 with rx = l the rise found at
q−1 has a counterpart at t. In fact B Q_x(t−1) ≤ Q_x(t) and
B a(x(t−1)) < a(xt).

Separately, at TopBase 2 q z with z prime and q > z, both doubling
quotients are multiples of three, so Q₂(q)+3 ≤ Q₂(z). If q > 2z,
then Q₂(q−1) ≤ Q₂(q). When q = iz+2 = 2r+1 for odd i ≥ 3 and prime r,
Q₂(r) < min(Q₂(z),3G) as well.

### Odd factors of the lower cofactor and divisors of the prime predecessor

With t = q−p and u = l(l+1)t as above, suppose B > 1. Unless there
is a Decrease strictly before u, **l is a power of two**. For l = rx
even and r > 1 odd, put j = rl+1. Both rlt and xjt are less than u.
The earlier comparisons give

    VB a(lt) = Q_x(t) Q_r(xt) a(lt) ≤ a(xjt) < a(u) = (V+1)a(lt).

This forces B = 1, excluding the odd factor in the B > 1 case.
See [GcdPure](A211384Track21GcdPure.lean).

For the distinct case with no Decrease before n itself, t = (l+1)d
and l even, every odd divisor b of l satisfies b² ≤ l. Thus l = 2
or 4 divides l. When l > 2 the precise doubling from ld/2 to ld
decreases Q₂, by [InteriorLast](A211384Track21InteriorLast.lean).

At TopBase p q z with p or z odd and pz ≤ q, we have
Q_p(q−1) ≤ Q_p(q) ≤ Q_p(qz), also bounding the permitted divisors of
q−1. In particular, if p is odd and z divides q−1 then **q < pz** and
**a(q) < G**. These tests work even for composite z.
See [PrimePrior](A211384Track21PrimePrior.lean).

At First p p z with z ≥ 3 write U = Q_p(z), W = Q_p(pz), K = M(pz)/a(z).
If any divisor x > 1 of pz−1 has Q_p(x) ≥ U, then U−W < K and K does
not divide W. In the pure cube case z = p, every such divisor satisfies
Q_p(x) ≤ W, including p−1 and p+1.

### The last doubling, binary exponents and prime cubes

For t = (l+1)d with l even and no Decrease before n,
[InteriorSplit](A211384Track21InteriorSplit.lean) gives
Q_c(d) Q_x(d) = V for every cx = l, even when both factors are even.
For l > 2, [InteriorChain](A211384Track21InteriorChain.lean) gives
Q₂(cd) = Q₂(d) for every 2c dividing l, before the strict fall at ld.

Independently, every aligned step with l = 2^i and i > 0 has
i in {1,2,4,8,16} or i ≥ 28 with 4 dividing i. In the latter case
16 dividing i forces 32 dividing i. The [sieve](A211384Track21GcdSieve.lean)
excludes the odd multiples of 29 exponents in this range using the
coprimality of a(l) and a(l+1).

At First p p p put T = Q_p(p−1), W = Q_p(p²−1), U = Q_p(p) and
P = Q_{p+1}(p−1). Then T ≤ W ≤ Q_p(p²) < U and T divides (W−T)(P−T).
[ThreeCubeStrong](A211384Track21ThreeCubeStrong.lean) shows that
U−T ≤ 2^120 forces W = T and, for every k dividing p+1,

    Q_p(k(p−1)) = T,     Q_k(p(p−1)) = Q_k(p−1).

For p ≤ 1250001 that would require p ≡ 1 modulo 12. The general estimate
used here is Q₃(x) > 2^2378 for x ≥ 5007974400 with no Decrease before 3x,
by comparing nine doublings with a certified multiple of 4890600.

### Exact factorization with no divisibility condition on the gap

Write t = q−p, k = l+1, u = lkt, F(i) = Q_i(t). With no Decrease before
n, whenever l has an odd divisor greater than one,
[InteriorPower](A211384Track21InteriorPower.lean) gives
**F(xy) = F(x)F(y) for every xy dividing l**, even if both factors are
even. In particular l = 2^j c with odd c > 1 gives V = F(c)F(2)^j.

Under the weaker hypothesis of no Decrease strictly before u, suppose l
is even. For each rx = l with r > 1,
[GridSquare](A211384Track21GridSquare.lean) gives
F(x) Q_r(lt) ≤ V and B Q_r(lt) ≤ Q_r(xt). At r = 2 this gives two
losses from xt, both at 2xt and at kxt, each by a factor at least B.

If B > 1, l = 2^i. When i ≥ 2 we have 6 dividing t and t ≠ l.
For each prime s dividing k, 2^c dividing i implies 2^(c+1) divides s−1.
At every t = rd with r,d > 1, either Q_r(kd) < Q_r(ld) or

    Q_l(d) = V,   Q_k(d) = V+1,   Q_r(ld) = Q_r(kd) = B Q_r(d).

In the latter case Q_x(yd) = Q_x(d) for each x dividing l and odd y
strictly between rl and rk. See [GcdReduce](A211384Track21GcdReduce.lean).

Separately, at First p q z, z ≥ 3, put K = M(qz)/a(z). For any mt = qz−1,
t > 1 and p or m odd, Q_p(t) ≥ Q_p(z) would force the loss
Q_q(z)−Q_q(pz) to be less than K and gcd(K,G) not to divide H.
At prime z, gcd(a(q),Q_p(z)) cannot divide H either.

### Locating both sides of a doubling loss

[InteriorTwo](A211384Track21InteriorTwo.lean) certifies
Q₂(d) < Q₂(2d) for 105000 < d ≤ 2500000 using 31 interval comparisons.
For aligned steps and u = l(l+1)(q−p), if l is even and there is no
Decrease strictly before u, this forces p > 5000001. If also B > 1,
write q−p = 2d and z = ld. [GridTwice](A211384Track21GridTwice.lean)
gives z > 2500000 and all three inequalities

    B Q₂(d) ≤ Q₂(z),   B Q₂(2z) ≤ Q₂(z),   B Q₂((l+1)z) ≤ Q₂(z).

Under no Decrease before n, if 4 divides l and l has an odd factor
greater than one then q−p > 2500000. For even l > 2 with l+1 dividing
the gap, the stronger conclusion (q−p)/(l+1) > 2500000 holds.

For First p q z with 5 ≤ p ≤ q and q ≥ 25000, z > 625000.
At TopBase 3 q z with q ≥ 41426 the bound is z > 1250000.
[TripleFloor](A211384Track21TripleFloor.lean) uses six triplings to get
Q₄(x) > 2^3568 at x ≥ 3565247400 with no Decrease before 4x.
For odd prime z and pz dividing q−1, every mt = qz−1 with t > 1 and
p or m odd gives Q_p(t) < Q_p(z) by coprimality at q.

### One interior block and a restriction independent of the larger prime

At a first decrease, let \(G=\gcd(Q_p(z),Q_q(z))\). If \(x=mt+1\le qz\)
is a unit step, \(t>1\), p or m is odd and
\(Q_p(x)\le Q_p(qz)<Q_p(z)\le Q_p(t)\), then \(a(x)<G\).
[UnitTransfer](A211384Track21UnitTransfer.lean) applies this at x=q.
For maximal z, if z is composite, \(26\le z<q,\ m(z-1)=q-1\),
p or z is odd, p or m is odd, and either \(G\le a(q)\) or \(pz\le q\),
then the interior test \(I+e\,a(z-1)<2A\) at p alone forces Bad z.
There is also a version at \(m(z-1)=qz-1\) using the gcd with the pitch.
[TripleProduct](A211384Track21TripleProduct.lean) extends the
predecessor test for prime z to \(p\le833317,\ 3p\le q\).

In the aligned case with no Decrease before n, **even l forces
\(q-p>2500000\)**, with no upper bound on q.
[InteriorClass](A211384Track21InteriorClass.lean) reduces a smaller
gap to \(l=2^j\) with j even. Thus \(2l+1\) is divisible by three.
Write \(q-p=6d\). The midpoint of \([p-1,q-1]\) is an odd multiple
of \(9d\). Therefore \(Q_2(9d)\le Q_2(6d)\), contradicting a
[51-interval certificate](A211384Track21InteriorFraction.lean)
by [InteriorEvenFar](A211384Track21InteriorEvenFar.lean).

If instead B > 1 with no Decrease strictly before u, then for every
\(0<r<l\) and \(lt\le rx\le(l+1)t\), one has
\(Q_r(x)=\lfloor a((l+1)t)/a(x)\rfloor\) by
[GcdBand](A211384Track21GcdBand.lean). The entire row is nonincreasing.
For \(t=rd,\ 1<r<l,\ d>1\), equality at the endpoints forces the
constant value \(B Q_r(d)\).

### Aligned steps through width 1250000 for arbitrarily large primes

For every aligned step, [QuadWidth](A211384Track21QuadWidth.lean)
proves **Decrease n if \(t=q-p\le1250000\)**, extended to 2500000
for even l. There is no restriction on q. This produces a smaller
quotient decrease. Turning it into an earlier bad step remains open.

* Under no Decrease before n, [OddBox](A211384Track21OddBox.lean)
  puts \(2500000<rt<5007974400\) for every proper divisor \(r>1\)
  of odd l when \(t\le1666666\).
* [QuadFloor](A211384Track21QuadFloor.lean) uses three verified
  triplings to give \(2^{1100}<Q_4(x)\) for \(2500000\le x,\ 4x<n\).
  In contrast \(Q_4(t)\le2^{1100}\) for \(105105\le t\le1250000\).
  Writing \(l=rs\) with \(r>1,\ s\ge4\) gives \(Q_4(rt)=Q_4(t)\).
  The remaining composite case \(l=9\) fails the odd square test.
  The rectangle with \(4\mid l+1\) gives the same contradiction at
  \(x=lt\). Thus [QuadPrime](A211384Track21QuadPrime.lean) leaves
  only primes \(l\equiv1\bmod4\).
* For \(l\ge17\), multiply \(4t\) by \((l+3)/4\) and compare the
  row \(l-2\) with the row l at \((l+1)t\).
  Since \((l-2)(l+3)=l(l+1)-6\), [QuadShift](A211384Track21QuadShift.lean)
  gives \(Q_{l-2}(4t)\le V\). Hence \(a(4(l-2)t)\le2^{1100}a(lt)\).
  But \(8(l-2)\ge7l\), contradicting the
  [growth bound at seven halves](A211384Track21QuadAdvance.lean)
  for \(lt>5000000\). At \(l=13\), use \(4(7t/2)=14t\) instead.
  At \(l=5\), the rectangle and divisibility give
  \(Q_3(5t/2)\le Q_3(5t)=Q_3(t)\), excluded by
  [QuadHalf](A211384Track21QuadHalf.lean).
* With \(B>1\) and no Decrease strictly before \(u=l(l+1)t\),
  [GcdFifth](A211384Track21GcdFifth.lean) gives a strict inequality
  \(Q_r((l+1)d)<Q_r(ld)\) for **every** \(t=rd,\ r,d>1,\ d\le1250000\).
  These two bases need not divide one another.

For First p q z with \(5\le p\le q,\ q\ge13166\) one now has
\(625000<z\). In particular [TripleResidue](A211384Track21TripleResidue.lean)
and [TripleShort](A211384Track21TripleShort.lean) give \(p>1250000\)
at any First p p p or First p q p with \(5\le p\le q\), and
\(q>1250000\) for First p q q with \(3005\le p\le q\).
For example, \(4(q-1)\) or \(4(q+1)\) divides \(q^2-1\) for odd q.
The comparisons at the predecessor exclude these divisors.

### Transferring bounds through divisors of qz−1

For a first decrease at pqz take mt=qz−1 with t>1 and p or m odd.
If z≥3 and a(pz)·pitch(q,z)≤a(qz), then Q_p(t)≤Q_p(qz).
If Q_p(t)≥Q_p(z), the failure can be traced to an individual prime
r dividing z, different from q. The gcd of Q_p(z) with the part of
Q_q(z/r) missing from Q_r(z/r) does not divide the upper gcd.

With q≥3, pz≥5,007,974,400 and 3z≤t≤5,000,000, the term a(qz)
must equal its modulus and exceed a(z)·a(qz−1). In this range z has
at least two distinct prime factors other than q.

For z=q^i the transfer gives Q_p(t)<Q_p(z) unconditionally under
the stated factorization and parity conditions, and Q_p(t)≤Q_p(qz)
when p≤q. For z=q and p≤q the checked comparison intervals now
give q>1,250,000, including p=2.

### Reduced widths and the odd cofactor

Put t=q−p. In the B>1 grid, assume no decrease strictly before
l(l+1)t and t=rd with r,d>1. If Q_r(ld)≤Q_r((l+1)d), the reduced
width d exceeds 2,500,000 when r≥4 or when l=2 and r is odd.
For every c dividing l the quotient Q_c(sd) equals Q_c(d) at all
odd proper divisors s of r. Also Q_c(x)≤Q_c(d) for 1<x with
2x+2d≤t. If r is even and exceeds l+1, or r>2(l+1), the reduction
gives an ExactWidth at d.

Under the stronger assumption of no decrease before the aligned
index n, t and l+1 have no common odd divisor above one for
t≤5,000,000. For t≤2,500,000 we have 1,250,000<t≤2,499,998,
l odd with l≤2,857,145, and either (l mod 3,t mod 6)=(1,0) or
(2,2). In particular n<40,000,100,000,000,000,000 in that range.
The factor three in l is eliminated by a comparison of Q₃(t)
with the square of Q₂(t).

### Quotient loss and the last greedy multiple

For a first decrease at pqz put G=gcd(Q_p(z),Q_q(z)) and
H=gcd(Q_p(qz),Q_q(pz)). If 1<t<z and the product of the two
quotients at t is at least the product at z, then G·a(t)<H·a(z).
In particular if z is a product of two primes, one at least 500,
and 128H≤127G, at least one quotient rises from z−1 to z.

Suppose z≥26 is composite. With 2H≤G and both interior tests
(narrow p z and narrow q z), either z is a smaller counterexample
or a(z)=M(z)>2a(z−1) and z is not a prime power. In the latter
case both side terms are below three times their own moduli.
For 3H≤G both equal their moduli. For H=1, if neither side equals
its modulus, both equal twice their moduli, G=2, and the gcd of
the moduli is a(z)=2a(z−1)+j with 1≤j≤3. Thus a common divisor
greater than three of both moduli and 2a(z−1) forces descent
in this last test.

There is also a test using only narrow q z. Suppose the interior
increase from p(z−1) to pz−1 is less than a common divisor of
M(pz) and a(p(z−1)). This holds for p=2 and 2z−1 prime. A rise
of Q_q and descent to z follow if K=M(pz)/a(z) is at most
Q_p(z)−Q_p(qz), if K divides Q_p(qz), or if gcd(K,G) divides H.
The first condition holds in particular for 2H≤G and a(pz)≠M(pz).

### First decreases with a large prime and with base q²

Suppose p≤q at the first decrease. [TripleFourFloor](A211384Track21TripleFourFloor.lean)
gives z>1,250,000 if p≥7 and q≥152. The same lower bound holds
for p=3 with q≥162 and TopBase. For p=5 and q≥96, z>1,000,000.
The comparisons use a verified Q₂(4,867,500)>2^800 and bound
early quadruplings by later triplings.

[TripleSquare](A211384Track21TripleSquare.lean) shows that for
z=q²≤1,250,000 either p=2 with q in {641,857,929,1097}, or
p=5 and q>1000. The binary argument uses divisors of q³−1 with
odd complementary factor. In all cases z=q² implies q≥641.

### Divisors on both sides of the aligned grid

When B>1 and there is no earlier decrease strictly before l(l+1)t,
write l+1=rs, with r,s>1. If r divides t, every pair of primes
i dividing r and j dividing s gives a first decrease at l(l+1)t.
For z=l(l+1)t/(ij) the ratio Q_i(z)/Q_i(jz) is at least B.
For any l+1=rm with 1<r≤t one also has B·a(l(mt−1))<a(lmt).
In the band (2m−1)t≤r−2≤2mt an odd jump above five million
is required at mt+1, with B·a(mt)<a(mt+1)=M(mt+1).

Under no decrease before n, for t≤2,500,000 every factorization
l=rs with r≤s has r≤20. [InteriorHalvingPower](A211384Track21InteriorHalvingPower.lean)
iterates a comparison at odd integers just above half the scale
to bound a constant row Q_r(t) by powers of Q₂(t).

### Jumps on both sides of the first decrease

The one-sided comparison can end at any i=m(z−1)<pz with m positive and
q or m odd. For a positive common divisor D of M(pz) and a(i), it suffices
that M(pz) plus the interior increase a(pz−1)−a(i) rounded down to a
multiple of D is at most (Q_p(z)−Q_p(qz))a(z). This gives a rise of Q_q,
and with narrow q z gives descent for composite z≥26.

For 2(z+1)≤p and z+1≤q we have G·a(z)<H·a(z+1). If 2H≤G this
forces a(z+1)=M(z+1)>2a(z). With both interior bounds, composite
z≥26 and no descent to z, a(z)=M(z)>2a(z−1) as well.

Before the first decrease an odd d>2 with a(d)>2a(d−1) must exceed
five million. [RatioOdd](A211384Track21RatioOdd.lean) proves that
if d≤15,000,000 it needs at least three distinct prime factors.
For two primes r<s and d=rst one would have t>1, G=H=1 for
the triple (r,s,t), and Q_r(st)=Q_r(t), forcing st>5,000,000.

Thus for odd composite z from 26 through 15,000,000 with at most
two distinct prime factors, 2H≤G and both interior bounds suffice
for Bad z, with no size condition on p and q. For even z below
15,000,000 in the right-hand comparison above, z+1 has at least
three distinct prime factors without any interior hypotheses.
In the B>1 aligned grid with no decrease before l(l+1)t, if
t=q−p<l and t<15,000,000 the same conclusion holds for t+1.

### Closing the square list and the composite cofactor case

[TripleLast](A211384Track21TripleLast.lean) rules out all four binary
square candidates via divisors of q³−1 and bounds on the last two
greedy jumps at those divisors. [TripleFiveScale](A211384Track21TripleFiveScale.lean)
gives z>1,298,000 for First 5 q z with q≥96. Thus **First p q (q²)
and p≤q imply q²>1,250,000** without exceptions.

For aligned n with t=q−p≤2,500,000 and no Decrease before n,
[InteriorFactorSmall](A211384Track21InteriorFactorSmall.lean) gives
**l prime**. It eliminates the remaining small factors by certified
multiplications of a(xz)a(yz)≤a(xyz)a(z) and the flat quotient
equalities. The case of an odd prime l is still possible under
these tests.

### A small prime divisor of a maximal base

For TopBase p q (rx) with prime r<q, x>1 and p or r odd,
Q_p(x)≤Q_p(qx)≤Q_p(qrx). If the only prime factors of rx are
among p and r, then K=M(prx)/a(rx) divides Q_p(x).
Suppose 2H≤G, rx≥26, narrow q (rx), and three times the interior
increase from p(rx−1) to prx−1 is at most a(p(rx−1)).
[GcdTopSide](A211384Track21GcdTopSide.lean) gives descent to rx
unless 2H=G and K=Q_p(x)=Q_p(qx)=Q_p(qrx).
Under both narrow bounds, failure to descend additionally implies
gcd(Q_p(x),Q_r(x))=1 and Q_r(px)=2Q_r(x).

In the B>1 aligned grid with no decrease strictly before l(l+1)t,
the remainder t mod r is never one for r a nontrivial proper divisor
of l+1. Under no decrease before n and t≤2,500,000,
[InteriorFactorLast](A211384Track21InteriorFactorLast.lean) sharpens
the remaining prime range to l+1≤2,500,000.

### Every exponent of the larger prime

[TriplePowerFinal](A211384Track21TriplePowerFinal.lean) proves
**First p q (q^i) with p≤q implies q^i>1,250,000** for every i.
The binary case uses the divisors of q^(i+1)−1 having odd complementary
factor. For odd p and q≥87, [TripleTernary](A211384Track21TripleTernary.lean)
works for arbitrary z when p≤q, with TopBase needed only for p=3.
For smaller q the bounds on qz leave a finite list of powers.
The proofs use intermediate products strictly below pqz and bounds
on the quotients at divisors of the predecessor. The remaining
power 7^7 at p=q=7 uses a separate comparison with scales 6 and 3.

[TripleWideFive](A211384Track21TripleWideFive.lean) gives the
stronger bound z>1,298,000 for First 5 q z with q≥39.

### Odd jumps at a repeated prime

Suppose d=x²y with x,y odd primes, d<N, no Decrease before N and
2a(d−1)<a(d). [RatioSquareFar](A211384Track21RatioSquareFar.lean)
proves **x>1,250,000 and yx>5,000,000**. In addition
2(x−1)a(x)<x·a(x+1), and x+1 is neither a prime power nor a
product of two primes. In particular a(x+1) equals its modulus or
twice its modulus.

Indeed a(d)=M(d) and both quotients at x are unchanged by the
other prime. For each divisor u>1 of x²−1, the jump at d and the
greedy bound at x² imply Q_y(u)<Q_y(x). Using u=x+1 gives the
successor test. If yx>5,000,000, take 4(x−1) or 4(x+1), whichever
divides x²−1, and use the growth bound at seven halves. The other
case uses both the verified table and the strict comparison of
[RatioSquareInner](A211384Track21RatioSquareInner.lean) at an
intermediate product below d. This comparison works even for equal
quotients at d.

Consequently First p q z with z=x²y odd, 2H≤G and both narrow
bounds implies Bad z and Earlier(pqz) if x≤1,250,000 or xy≤5,000,000,
in particular for z≤6,250,000,000,000. The interior and loss
hypotheses are essential to this deduction as presently proved.

### Interior tests using a side multiplier

Write G and H for the lower and upper gcds. If a(pz) = k M(pz)
and kH ≤ (k−1)G, a common divisor of M(pz) and a(p(z−1)) larger
than the interior increase forces a rise on the q side. For a composite
base z ≥ 26 the narrow q test then gives Bad z. The inequality on k
holds automatically for k ≥ G. At p = 2 a prime 2z−1 certifies
the interior test. The maximal base lemmas give further restrictions
when all prime divisors of z other than p equal a smaller prime r.

For a first decrease with p = 5 ≤ q the base exceeds 350,000.
If qz exceeds 38,940,000 the base exceeds 1,298,000.

### Descent without assuming a factor of two

When z ≥ 26 is composite and both interiors are narrow, the base
condition (G−H)a(z) ≥ G M(z) suffices for Bad z. Writing A = a(z−1)
and a(pz) = k M(pz), another sufficient condition is
k ((G−H)A−2H) ≥ G A. In the binary case with z a power of two,
z ≥ 3 and 2z−1 prime, the binary quotient cannot rise and the
other quotient must rise.

If k ≥ 2, kH ≤ (k−1)G, k M(pz) ≤ a(pz) and only the p interior
is narrow, then Q_q(z−1) A < Q_q(z) (A+2).

### Testing earlier composite steps using both rounded quotients

For d dividing a(i), put C = 1 + d − ((a(i−1)+1) mod d).
This is the least possible nonunit increase compatible with d.
If i ≥ 26 is composite, i ≤ z and Bad i fails, then

    a(z) ≥ B = a(i−1) + C + (z−i).

The earlier interior test can use C in place of 2 at i = z.
There is also a test requiring neither a rise hypothesis nor a specified
loss ratio. Let K = M(pz)/a(z), G be the gcd of the two lower quotients,
and H the gcd of the two upper quotients. Greedy rounding bounds Q_p(z)
by K times (1 + floor(a(pz−1)/(KB))). Round this down to a multiple of
lcm(G,K) and call the result P. Define Q the same way on the q side.
Round G−1 down to a multiple of pairCarry to get T, so H ≤ T.

At a first decrease, the previous row and the width between multiples
of pq imply the necessary inequality in stepFits

    G (Q_p(z−1) Q_q(z−1) a(z−1) + a(pq)) ≤ T P Q a(z).

First.step_descent gives Bad i and Earlier(pqz) if this fails.
Theorem residual_decrease shows that a decrease before N with no
Earlier N admits a least-product witness with p ≤ q, z ≥ 105,105,
qz > 5,000,000 and the inequality for every eligible i and d.
Theorem decrease_last_descent specializes to the composite z or,
for prime z, its predecessor. Forcing a failure is still open.

### Which earlier composites can fail the rounding inequality?

[Crossing](A211384Track22Crossing.lean) uses only the drop at z and
the weak reverse inequality at z−1, for p,q > 1 and z ≥ 3.
[Array](A211384Track22Array.lean) starts with the two array definitions
in the OMA statement, spelling ℕ as Nat. It derives the recurrence
without importing the conjecture. In these modules C is M(pqz) divided
by lcm(a(pz),a(qz)), where M denotes the greedy modulus.

* [Growth](A211384Track22Growth.lean) proves that at every unit step
  i > 1 we have a(mi) ≥ (m+1)a(i) for every m > 1.
* Crossing.witness shows any failed test at i ≤ z with d dividing a(i)
  forces z < 2i, a unit step at i, and a(z)−a(i)−(z−i) < d.
  Crossing.full_iff and [Last](A211384Track22Last.lean) reduce the search
  to the last eligible composite unit step with d = a(i). Its proposed
  bound is 2a(i)+(z−i).
* [Crossing.reset](A211384Track22Cut.lean) shows all tests pass when
  a(pz) = M(pz) and a(qz) = M(qz). More generally, if G > 8H,
  [Crossing.detect](A211384Track22Detect.lean) shows failure requires
  Q_p(z) = lcm(G,K) > K on at least one side, with K = M(pz)/a(z)
  on the p side and the analogous formula on the q side.
* [Exact](A211384Track22Exact.lean) replaces the lower estimate of
  a(pqz) by its actual value and T by H. For B ≥ a(z) this comparison
  holds exactly when (Q_p(z)−K)B ≤ a(pz−1) and the q inequality holds.
  At i = z some divisor fails exactly when z is a unit step and at
  least one side exceeds its modulus. This equivalence holds even
  without a decrease.

These restrictions do not yet force a failed test at a first decrease.
The modules build with Lean 4.33.1 using only the core library.
Starting in the research directory, run

```sh
src="$PWD"
out=$(mktemp -d)
(
  cd "$out" || exit 1
  export LEAN_PATH="$PWD"
  for suffix in Budget Last Window Array Growth Quotients Crossing Cut Half Product Detect Exact Peak Select Residual Opposite Cover Power Missing Attain Change Visible Weak Strict WeakSide WeakCut Raise Odd Small Back Uniform Spacing Near NearFactor Row Offset Semi Three Eventual PowerBack Split Neighbor Cubes Four High Sixteen SixtyFour DoubleStep Cost Six Flank OddCost Third FiveCost EvenCost BoundPair Distinct Successor Transfer Placement Amplify TripleCost NearTriple ThreeQR FiveTransfer FivePlace FiveSpace FiveQR Grid Room Space EvenSteps Distance Local TriplingGap Deletion DeleteGap DeletionList SquareChain Supports Many ThreeAll OddTriple Smooth SpaceFive FiveExtra FiveRatio FiveLinks FiveAll Clash Residues Straddle GainSeven SevenFar SevenTriple SevenSmall SevenBound SevenClose CloseRatio SevenCompare SevenNear SevenAway SevenQR WeakChoice WeakThin WeakBound Compress WeakFinite OddFinite Flat FlatJump ThirdLarge ThreeLarge LowFloor FlatSet SharedPeak TwoCenters Dyadic DyadicGap FourMod FourPlace OddBand FourClash Separated Nineteen Classes ThirtyNine Repeated FactorList BoundedPart TriPlace TriBand TriOdd TriGain TriNarrow TriBracket TriChoice TriFourth TriThird TriPrime TriEnd TriShift TriTransfer TriBudget TriCancel TriBound Rectangle ShortRect FirstRect RectRatio RectStep RectBack RectCost FixHalf FixSmall FixEleven FixBalance FixAway FixGap FixFive FixClose FixElevenQR FixThirteen FixSquare FixThirteenAway FixThirteenClose FixThirteenQR FixSeventeen FixSeventeenSquare FixSeventeenAway FixSeventeenClose FixSeventeenQR FixPlan FixLast FixLane FixPack FixFit FixAllSquare FixAllPlace FixAllClose FixAllAway FixAllQR FixOddQR FixOrder FixTriple Bend BendCost BendBase BendSingle BendShare BendFail BendEven OffsetK OffsetKRatio OffsetKRise OffsetKStrict OffsetKSemi OffsetKBoth OffsetKWitness OffsetKTriple OffsetKSplit OffsetKLoss OffsetKFlat OffsetKCap OffsetKOdd OffsetKCommon OffsetKReset OffsetKDescend OffsetKTransfer OffsetKAlternative OffsetKSmaller OffsetKPowers OffsetKBound OffsetKLeast BendReset BendPower BendSquare BendJoint BendFactor BendLarge EvenLowSquare EvenLowBalance EvenLowGap EvenLowBound EvenLowReset BendSide BendBoth BendLocal BendMeet BendEscape BendDivide BendCarry BendSplit FourOddStart FourOddMiddle FourOddCenters FourOddPack FourOddCount FourOddCost FourOddReserve FourOddCancel FourOddDivide FourOddRatio FourOddRatioTwo FourOddBuild FourOddLeast FourOddRepeat FourOddTwoCosts FourOddTwoLeast PrimeOrigin PrimeSide PrimeRoute PrimeEdge PrimeTouch PrimeChain PrimeGrid PrimeMany DebtBack DebtRatio DebtBoth DebtAll DebtPitch DebtStep DebtSquare DebtCross DebtFail TopScale TopCharge TopSharp TopCubic TopBottom TopSide JointHalf JointBounds JointProject JointBands JointSemi JointSpacing JointFamily EdgeTop EdgeLine EdgeCases EdgeCap EdgeWitness EdgeTriple SourcePair SourceReduce SourceDiagonal SourceSquare SourceUse JointEndpoint JointThree JointThreeAll JointFive JointFiveGap JointFiveAll JointOdd JointCeiling JointTail JointTailFlat JointTailLength JointTailPair JointTailFiveGap JointTailFive JointTailOdd RowPrime RowScale RowCoprime OffsetLFlat FourOddClosePlace FourOddClose FourOddAway FourOddSeparate FourOddInherit FourOddSecond FourOddPlan FourOddPair FourOddDyadic FourOddTiny FourOddSpan FourOddBoth FourOddFar FourOddLast FourOddThird FourOddReduce FourOddResult FourOddStretch FourOddSquarefree FourOddMiddleGap FourOddWide FourOddSupport FourOddAllThree FourOddDistinct JointTailUniform JointTailEvery JointTailSemi JointTailShrink JointTailLimit JointTailStraight JointTailDirect JointTailHead JointTailWidth JointTailRange JointTailClose JointTailReset OffsetLLift OffsetLPrice OffsetLRough OffsetLTogether OffsetLOrbit OffsetLPadding OffsetLOrder OffsetLEnvelope OffsetLSpread OffsetLExponent SharePrice ShareCross JointTailScale JointTailSorted JointTailTriple JointTailTripleAll JointTailFiveSpace JointTailFiveLinks JointTailAll OffsetLPriceStep OffsetLTelescope OffsetLTailGap OffsetLTail OffsetLAtPrime OffsetLShort OffsetLCeiling OffsetLCeilStep OffsetLCeilTail SmallList SmallProduct ResidueTree ListCap MaximalProduct ListBack FourListCosts FourListUpper FourListCenters FourListThird FourListLeast FiveOnly FiveRules FiveSeparation FiveRel FiveGaps FiveMixed OffsetLMersenneMod OffsetLMersenneLength OffsetLMersenneGap OffsetLMersennePrime OffsetLMersennePower OffsetLMersenneFermat OffsetLMersenneOrder OffsetLMersenneBlock OffsetLMersenneClash OffsetLMersenneBound JointFiveLayout FiveAnchor FivePlaceGap FiveExpand FivePick FiveNine FiveCertificate FiveLayoutProof OffsetLPeriodic OffsetLPeriodicChain OffsetLPeriodicBound OffsetLPeriodicSmooth PrimeScale FourBoundAdjust FourBoundPlace FourBoundRanges FourBoundSquare FourBoundFirst FourBoundPair FourBoundTriple FourBoundCases FourBoundSpace FourBoundSeven FourBoundThird FourBoundLast FourBoundResult OffsetLPeriodicRough OffsetLPeriodicFive OffsetLPeriodicResidual OffsetLPeriodicAny FourBoundElevenPlace FourBoundElevenSquare FourBoundMod FourBoundElevenSpace FourBoundElevenThird FourBoundElevenLast FourBoundElevenResult OffsetLEvenSpread OffsetLEvenSeparate OffsetLEvenTop OffsetLEvenCount OffsetLEvenSize EvenFiveClash OffsetLEvenTriple OffsetLEvenPair OffsetLEvenJump JointFivePlace JointFiveRange JointFivePack JointFiveBill JointFiveSegment JointFiveCount JointFiveRates JointFiveLedger JointFiveSortA JointFiveSortB JointFiveSortC JointFiveBound LayoutInsert LayoutRoom LayoutMax LayoutUpper LayoutCombine LayoutLimit LayoutPower LayoutComplete OffsetLEvenOdd OffsetLEvenCancel OffsetLOddVariable OffsetLEvenWindow OffsetLEvenPlace OffsetLEvenStop OffsetLEvenPeak MixedGap MixedStretch MixedThird MixedSpace MixedAway MixedEleven FourBoundThirteenPlace FourBoundThirteenExtra FourBoundThirteenRatio FourBoundThirteenFirst FourBoundThirteenPair FourBoundThirteenTriple FourBoundThirteenLast FourBoundThirteenLarge FourBoundThirteenShift FourBoundThirteenComparable FourBoundThirteenResidue FourBoundThirteenSpacing FourBoundThirteenSecond FourBoundThirteenResult FourBoundScaledFirst FourBoundScaledSecond FourBoundScaledInsert FourBoundScaledCost FourBoundScaledGrid FourBoundScaledOrder FourBoundScaledRatio FourBoundScaledThird FourBoundScaledLast FourBoundScaledBound FourBoundSevenSmallFirst FourBoundSevenSmallSecond FourBoundSevenSmallInsert FourBoundSevenSmallCost FourBoundScaledSevenRatio FourBoundScaledSevenThird FourBoundScaledSevenLast MixedNear MixedSupport OffsetLEndCost OffsetLEndOdd OffsetLEndEven OffsetLEndTen OffsetLEndBound OffsetLEndTwo OffsetLEndEarlier MixedBridge MixedFirst MixedPay MixedFlexible MixedMiddle MixedWindow MixedFull FourBoundMixedFit FourBoundMixedPrefix FourBoundMixedLarge FourBoundMixedFinish FourBoundMixedTransfer MixedSpread MixedSeven MixedDistance MixedRules MixedCross MixedLength MixedChain MixedHead MixedSize OffsetLFiveStep OffsetLFivePlan OffsetLFiveTail OffsetLFivePack OffsetLFiveSquare MixedRatio MixedLargest MixedNarrow MixedUniform MixedShape MixedRepeat MixedRepeatFactors MixedRepeatOverlap JointManySquare JointManyArray JointManyStart JointManyOne JointManyChain JointManyTwice JointManyMod JointManyEven JointManyFactors JointManyTotal MixedFloor FourBoundMixedNine FourBoundMixedNines FourBoundMixedPack FourBoundMixedFar FourBoundMixedSix FourBoundMixedNear FourBoundMixedRule FourBoundMixedForced FourBoundMixedSpare FourBoundMixedOne FourBoundMixedColor FourBoundMixedTrial FourBoundMixedDistance FourBoundMixedAcross FourBoundMixedAdjacent FourBoundMixedEnd FourBoundMixedRules FourBoundMixedChain FourBoundMixedHead FourBoundMixedBound FourBoundMixedTotal OffsetLSeventeenGap OffsetLSeventeenStart OffsetLSeventeenMid OffsetLSeventeenSecond OffsetLSeventeenHigh OffsetLSeventeenPack OffsetLSeventeenBound OffsetLSeventeenSmall OffsetLSeventeenSmallEnd OffsetLSeventeenLast MixedSeventeen JointManyLayout JointManyBudget JointManyBudgetUse JointManyBill JointManyRaise JointManySegment JointManySegmentSmall JointManyCost JointManyClip JointManyShift JointManySum JointManySumBound JointManyPlan JointManyPlanEnd JointManyShort JointManyLong JointManyLongCost JointManyCombined JointManyBlock JointManyFee JointManyData JointManySlice JointManySliceBounds JointManySliceCount JointManyDataLayout JointManyFilter JointManyLeast SpreadTrial SpreadPair SpreadResidue SpreadRow JointManyRest JointManyRestData SpreadEdge SpreadTwin SpreadMixed SpreadClass SpreadCover SpreadLayout OffsetLSevRule OffsetLSevFour OffsetLSevTrial OffsetLSevGap OffsetLSevColor OffsetLSevUnique OffsetLSevDistance OffsetLSevAdjacent OffsetLSevMiddle OffsetLSevLast OffsetLSevFirst OffsetLSevPair OffsetLSevTransfer OffsetLSevRules OffsetLSevChain OffsetLSevHead OffsetLSevBound OffsetLSevTotal SpreadLarge SpreadInduct SpreadFirst JointManyFour JointManyFourOrders JointManyFourSpacing JointManyFourPrice JointManyFourLeast FourBoundOneBase FourBoundOneColor FourBoundOneRows FourBoundOneTest FourBoundOneMixed FourBoundOneEdge FourBoundOneData FourBoundOneNormal FourBoundOneExceptional FourBoundOneReciprocal FourBoundOneChain FourBoundOneLayout FourBoundOneCombined FourBoundOneLeast SpreadAbsolute SpreadRise SpreadRiseChain SpreadRiseTwice SpreadRisePower SpreadRiseEven SpreadRiseOdd SpreadRiseTotal SpreadDouble SpreadDoubleEven SpreadDoubleOdd SpreadFixed Ridge RidgeStep RidgeBase RidgePrice RidgeBound RidgeCheck RidgeReset RidgeShare RidgeSquare RidgeProduct RidgeDescent JointFixedMiddle JointFixedLast JointFixedPair JointFixedTransfer JointFixedRoute JointFixedTwentyPair JointFixedTwentyMiddle JointFixedTwenty RidgePrevious RidgeBelow RidgeWidth RidgeRatio RidgeSlot RidgeInterior StepSmall StepPitch StepStart StepRange StepFive StepSemi StepLoss StepSixSeed StepSixRange StepSixSmall StepSixPitch StepSix StepInside StepDouble StepThird StepOppose StepStrict StepTie StepSpan StepPair StepTest FourBoundOneHalf FourBoundOneRange FourBoundOneBridge FourBoundOneGain FourBoundOneRule FourBoundOneUpper FourBoundOneSizes FourBoundOneExponent FourBoundOnePay FourBoundOneSquare FourBoundOneAvoid FourBoundOnePairs FourBoundOnePeel FourBoundOneFront FourBoundOneThreshold FourBoundOnePrime FourBoundOneSmall StepOrigin StepFirst StepHeight StepCount StepReserve StepBranch StepJump FourBoundOneShift FourBoundOnePure FourBoundOnePurePrice FourBoundOnePureChain FourBoundOnePureBound StepColor LevelMod LevelExcept LevelCarry LevelDivisor LevelGcd LevelLoss LevelPeak LevelBefore LevelStrict LevelEarlier LevelPredecessor LevelAlternative LevelSplit FourBoundOneTwinFive FourBoundOneTwin FourBoundOneFlexPlace FourBoundOneFlexPack FourBoundOneTwinRate FourBoundOneTwinChain FourBoundOneTwinBound FourBoundOneTwinLimit FaceMod FaceLift FaceTop FaceRatio FaceCompare FaceCase FaceExchange FaceFlat FaceCrossed FaceRepeat FaceChoose FaceSupport FourBoundOneSoloRate FourBoundOneSolo FourBoundOneSoloBill FourBoundOneSoloChain FourBoundOneSoloBound FaceSquare FaceRectangle FaceOffset FourBoundOneDualPlace FourBoundOneDualRange FourBoundOneDualRate FourBoundOneDual FourBoundOneDualRound FourBoundOneDualPay FourBoundOneDualCombine FourBoundOneDualChain FourBoundOneDualBound LevelInterval LevelExcess LevelAll LevelCover LevelComposite LevelInside FourBoundOneOmniRate FourBoundOneOmniRound FourBoundOneOmniTail FourBoundOneOmniPay FourBoundOneOmniPack FourBoundOneOmniCombine FourBoundOneOmniChain FourBoundOneOmniBound WideChoice WidePower WideBoth WideDeficit WideGap WideFlat WideChain WideProduct WideMerge WideBase WideSupport WideOverlap WideSecond WideExit WideTiny WidePick WideShared WideApart FourBoundOneInterRange FourBoundOneInterRoom FourBoundOneInterPlace FourBoundOneInterRate FourBoundOneInterPair FourBoundOneInterChain FourBoundOneInterFour FourBoundOneInterBound SpanSquare SpanExact SpanNext SpanMargin SpanDouble SpanDrop SpanDivisor SpanLeft SpanPower SpanPowerRise SpanPowerTie SpanMinimal SpanInner SpanShort SpanAny SpanBack SpanLeast SpanUniversal SpanRoof SpanHalf SpanBlock SpanRange SpanForward SpanSuccessor FourBoundOneJunction FourBoundOneJunctionRate SpanMesh SpanPrime SpanPrimeBack SpanAvoid EndFit EndWide EndEither StepLossPrice InterpOddFit InterpOdd InterpTwo InterpGain InterpCount InterpPrice InterpTop InterpCubic InterpWindow InterpTinyRow InterpTinyLower InterpTiny InterpTinyMiddle InterpTinyStrong InterpPair InterpSide InterpSideRatio InterpSplitLow InterpSplitFit InterpSplit InterpShift InterpShiftTwo InterpShiftFive InterpShiftWitness InterpShiftMirror InterpShiftPair InterpShiftRange InterpShiftGeom InterpShiftGrow InterpShiftShort InterpShiftInduct InterpShiftSemi InterpShiftData InterpShiftTable InterpShiftLimit InterpShiftTwelve InterpShiftTernary InterpShiftTwentyNine InterpShiftOdd InterpShiftPremium InterpShiftOddLarge InterpShiftRate InterpShiftStrong InterpShiftTriple InterpShiftMixed InterpShiftRates InterpShiftFinal InterpShiftFloor InterpShiftNear InterpNearFit InterpNear InterpFarCost InterpFarFit InterpFarRoom InterpFarTwo InterpFarChoose InterpFar InterpFarSmall InterpFarLast InterpOddStrong Halving HalvingFirst HalvingNine HalvingBinary HalvingLarge HalvingGrid HalvingPair HalvingReserve HalvingJump InterpPack InterpPackBound InterpExtraShift InterpExtraFit InterpExtraPowers InterpExtraRelative InterpExtraGain InterpExtraInherit InterpExtraTriple InterpExtraUniform InterpPackDigits InterpPackDivisors InterpPackCompute InterpPackData InterpPackMiddle InterpPackLimit InterpPackEven InterpPackThirtySeven GridCollect GridRoom GridPair GridSmall GridThree GridCost GridOdd GridFourth InterpExtraLoss InterpExtraBound InterpExtraDvd InterpExtraAllQ InterpPackAligned InterpPackCompare InterpPackCharge InterpPackAvoid InterpPackWidths InterpPackLarge InterpPackOrdered InterpPackPrefix GridLane GridLaneSmall GridLaneAll GridLaneSupport GridLaneCost InterpExtraCount InterpExtraWindow InterpExtraRoutes InterpExtraFold InterpExtraMedium InterpExtraOddCases InterpExtraSeven InterpExtraFive InterpExtraGeneral InterpExtraGeneralBound InterpExtraGeneralUniform InterpExtraAvailable InterpExtraBinary InterpExtraQuadratic InterpExtraThreshold InterpExtraThree InterpExtraThirdFold InterpExtraThirdBound InterpExtraThirdUniform InterpPackPredecessor InterpPackReach InterpTieEven OriginRange OriginCount OriginCubic OriginHigh OriginSplit InterpTieGap InterpTiePrice InterpTieScale InterpTieWindow InterpTieRows OriginPayment OriginCube OriginArea OriginRow OriginOffset OriginInterior OriginCharge OriginDrop OriginForce OriginBlock OriginTall OriginProject OriginSlope OriginPrice OriginPriceLeft OriginPricePeak OriginSharp OriginSharpCancel OriginSharpLeft OriginSharpPeak OriginFraction OriginShift OriginScale OriginScaleSquare OriginScalePeak OriginEqual OriginTriple OriginShare OriginFifteen OriginNinth OriginFit OriginPart OriginSpan OriginSpanLimit OriginRung OriginRungProduct OriginRungCover OriginRungBuild OriginRungTop OriginRungCancel OriginRungStrict OriginRungWide OriginRungBase OriginCorner OriginCornerCancel OriginCornerPower OriginCornerLink OriginCornerExchange OriginCornerCross OriginCornerMove OriginCornerStrip OriginCornerSplit OriginCornerOrders OriginCornerOrderGrid OriginCornerOrderPeak OriginCornerPath OriginCornerFull OriginCornerAcross OriginCornerActual OriginCornerSeparation OriginCornerSquare OriginCornerJoint OriginCornerNumerator OriginCornerFraction OriginCornerPrice OriginCornerRise OriginCornerRiseCost OriginCornerRiseCross OriginCornerRiseShare OriginEqualExact OriginFourthScale OriginFourthTop OriginFourthDiff OriginFourthClose OriginFourthTransfer OriginFourthWindow OriginFourthLocate OriginFourthPower OriginFourthJoint CofaceInterval CofaceScale CofaceFactor CofaceLift CofaceAsk CofaceOverlap CofaceException CofaceIncrement CofacePair CofaceCross CofaceRaw CofaceMerge CofaceCorner CofaceShift CofaceWindow CofaceSupport CofaceSurge CofaceThirds CofaceThirdsCost CofaceThirdsPower CofaceTwice CofaceTallWindow CofaceTallDeleted CofaceBinaryIter CofaceOffset CofaceBackPoint CofaceFront CofaceFrontLimit CofaceInnerJump CofaceLastJump CofaceFive CofaceFiveFit CofaceFourPrice CofaceOddFit CofaceBackStack CofaceReflect CofaceReflectPower CofaceReflectFactor CofaceReflectHalf CofaceReflectFit CofaceReflectProper CofaceReflectAt CofaceReflectAll CofaceReflectRepeat CofaceReflectPowers CofaceReflectTwoFit CofaceReflectTwo CofaceReflectDirect CofaceForwardWindow CofaceForwardPrice CofaceForwardShift CofaceForwardMixed CofaceWalkFit CofaceWalkStep CofaceWalkPower CofaceWalkFactor CofaceWalkLarge CofaceSlowStep CofaceSlowBlock CofaceSlowStack CofaceSlowFactor CofaceSlowFit CofaceSlowDoubling CofaceSlowCap CofaceSlowPeak CofaceSlowTransfer CofaceSlowWeak CofaceSlowHalf CofaceSlowWeakCap CofaceSlowEarlier CofaceSlowDeletion CofaceTailIntersect CofaceTailProfit CofaceMirrorGain CofaceMirrorCost CofaceMirrorRoute CofaceMirrorCommon OrbitReach OrbitCancel OrbitInside OrbitRecord OrbitGain OrbitDropRate OrbitDemand OrbitCeil OrbitCover OrbitPaid OrbitPrice OrbitLowerPrime OrbitStep OrbitAfter OrbitSpan OrbitSpanTiny OrbitSpanPair OrbitOne OrbitFixed OrbitSkew OrbitStride OrbitStridePower OrbitStrideThree OrbitStrideTop OrbitStrideOdd OrbitStrideWide OrbitStrideAbove OrbitStrideFactor OrbitCenter OrbitCenterStep OrbitCenterStack OrbitCenterBinary OrbitThreeDivide OrbitThreeShare OrbitThreeTake OrbitMixedPrice OrbitMixedWindow OrbitTrimPair OrbitTrimFamily OrbitFinalWindow OrbitFinalPart OrbitSourceDepth OrbitSourceWindow OrbitCodeSplit OrbitForkWindow OrbitForkRoom OrbitForkSpacing OrbitPrivateOverlap OrbitShadeStep OrbitShadeDepth OrbitReverse OrbitReverseLimit OrbitReverseAt OrbitReverseCost OrbitReverseLost OrbitReversePredecessor OrbitTightBand OrbitTightCross OrbitTightFactor OrbitTightToll OrbitTightCharge OrbitTightReverse OrbitTightArbitrary OrbitTightLedger OrbitTightFree OrbitTightDecompose OrbitTightResidual OrbitTightFloor OrbitTightGap OrbitTightSwitch OrbitTightSpill OrbitMeshBase OrbitMeshRigid OrbitMeshDrop OrbitMeshEdge OrbitMeshFlank OrbitMeshLocal OrbitMeshOpposite OrbitMeshJump OrbitMeshNeighbor OrbitMeshLift OrbitMeshSmall OrbitMeshHalf OrbitMeshGreedy OrbitMeshFactor OrbitMeshSquare OrbitInsetStart OrbitInsetLift OrbitInsetSeed OrbitInsetRows OrbitInsetWitness OrbitInsetSource OrbitInsetForce OrbitInsetAbsorb OrbitInsetShift OrbitInsetBox OrbitInsetProduct OrbitInsetWide OrbitInsetCells OrbitInsetBoth OrbitInsetFree OrbitLayer OrbitLayerBound OrbitLayerTail OrbitJunction OrbitJunctionScale OrbitJunctionRise OrbitJunctionTriple OrbitJunctionHalf OrbitJunctionLow OrbitJunctionRatio OrbitJunctionRecover OrbitJunctionStrict OrbitJunctionMiddle OrbitJunctionMod OrbitJunctionPrime OrbitJunctionPin OrbitSeam OrbitSeamFlat OrbitSeamReset OrbitSeamBand OrbitSeamPrior OrbitSeamDivisor OrbitSeamBalance OrbitSeamTest OrbitArc OrbitArcSquare OrbitArcInterior OrbitArcMirror OrbitArcGrid OrbitArcOdd OrbitArcFactor OrbitArcTriple OrbitArcInherit OrbitArcStair OrbitArcPowers OrbitArcLinear OrbitArcNormalize OrbitArcList OrbitArcLattice OrbitArcFloor OrbitArcConflict OrbitArcReject OrbitArcAll OrbitArcLoss OrbitArcLong OrbitArcWindow OrbitBow OrbitBowScale OrbitBowHalf OrbitBowUnit OrbitBowResidue OrbitBowRemainder OrbitBowTransfer OrbitBowWeighted OrbitBowAdjacent OrbitBowCenter OrbitBowHalfLift OrbitBowRise OrbitBowFlat OrbitBowSmall OrbitBowIndex OrbitBowDivisor OrbitBowCofactor OrbitBowCarry OrbitBowRounding OrbitBowSquare OrbitBowDouble OrbitBowReduce OrbitBowTest OrbitBowThreshold OrbitBowModulus OrbitBowBalanced OrbitBowMultiple OrbitBowException OrbitBowScaleFactor OrbitBowUniversal OrbitBowRecover OrbitBowExact OrbitBowDetect OrbitBowSupport OrbitBowAutomatic OrbitBowFixed OrbitDirect OrbitDirectFull OrbitDirectBudget OrbitDirectStep OrbitDirectBoth OrbitDirectRatio OrbitDirectNext OrbitDirectUpper OrbitDirectCross OrbitDirectSquare OrbitDirectCommon OrbitDirectRemainder OrbitDirectLoss OrbitDirectPartial OrbitEvenWide OrbitEvenScale OrbitEvenBalance OrbitEvenForce OrbitEvenUnified
  do
    f=A211384Track22$suffix
    lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
  done
)
```

### Choosing a prime pair at the least decrease

[Select](A211384Track22Select.lean) proves that any decrease below n
gives a [Peak](A211384Track22Peak.lean) below n. At the least product,
choose p,q,z maximizing Q_p(z)a(qz), so the ratio of this quantity to
a(pqz) is also maximal. If z = rx with r prime, x > 1, and p,r are
not both two, then

    Q_p(x) ≤ Q_p(qx) ≤ Q_p(rx).

The first inequality uses minimality of the product. The second
uses maximality after exchanging q and r.

Write U = Q_p(z), V = Q_q(z), W = Q_p(qz) and D(u,v) = u/gcd(u,v).
Suppose U divides D(Q_p(x),Q_r(x)). Then Q_p(x) = Q_p(qx) = U
and gcd(U,Q_r(x)) = 1. [Opposite](A211384Track22Opposite.lean)
and [Cover](A211384Track22Cover.lean) show that

    1 < D(U,W) divides D(V,Q_q(x)).

In particular V cannot divide Q_q(x). This uses divisibility of the
term at pqx into the term at pqrx and cancellation of Q_r(x).

[Power](A211384Track22Power.lean) rules out simultaneous equality
of both side terms with their greedy moduli at a Peak whenever
**z is any prime power of exponent at least two**, including powers
of two. One can take p odd. Every proper divisor of pz divides
either z or px, so a reset at pz gives the divisibility hypothesis
above. The analogous reset at qz would give V dividing Q_q(x).
For these bases the sharpened test fails at the base exactly when
the step there is one. The existence of a unit step remains open.

### Prime power quotients and earlier equalities

[Attain](A211384Track22Attain.lean) shows that if K = M(pz)/a(z)
is a prime power, a single prime deletion z = rx, r ≠ p, supplies K
as D(Q_p(x),Q_r(x)). At a Peak with composite z and a(pz) = M(pz),
if U = Q_p(z) is a prime power this forces

    Q_p(x) = Q_p(qx) = Q_p(rx) = U.

[Change](A211384Track22Change.lean) obtains another Peak at p,r,qx
and proves V does not divide Q_q(x). Hence a reset is impossible for
p = q under these hypotheses. [Visible](A211384Track22Visible.lean)
then proves that for p = q and prime power U the original comparison
fails at the composite base precisely when the step there is one.
The same equivalence holds if U divides V and the p side exceeds
its modulus.

[Weak](A211384Track22Weak.lean) extracts a first nonincrease after
product 12 from any decrease. This selection allows equality at the
top. Product 12 itself has Q₂(6) = Q₂(2). Its nontrivial common
factor suffices for the strict bound in
[Strict](A211384Track22Strict.lean). At a first nonincrease
with composite base z, either side with a prime power quotient
exceeds its own modulus. [WeakSide](A211384Track22WeakSide.lean)
gives the same conclusion on the p side when z = rx and all prime
divisors of z belong to {p,r}. In particular **both** sides strictly
exceed their moduli when z is a prime power of exponent at least two.
[WeakCut](A211384Track22WeakCut.lean) gives an exact test in the pure
power case p = q and z = p^k ≥ 3. The nonincrease holds precisely
when a(p²z−1) < Q_p(z)²a(z). These results leave open whether
a nonincrease after product 12 is possible.

The optional [Bridge](A211384Track22Bridge.lean) also imports the
OMA statement. It proves agreement at every index and identifies
the decrease predicate in the statement's notation. A failed
comparison at any eligible composite gives a smaller counterexample
in that notation. To check this file, put the core outputs above
and the OMA build with Mathlib on LEAN_PATH. The proof uses neither
the conjecture nor any axiom beyond propext, Classical.choice and
Quot.sound.

### Uniform quotient bounds and nearby jumps

Suppose every admissible comparison with product strictly between
12 and n is a strict increase. For each b, [Uniform](A211384Track22Uniform.lean)
gives an explicit T(b) such that **Q_p(x) ≥ b for every prime p**
once x ≥ T(b) and px < n. The threshold is very large.

* At odd p, [Raise](A211384Track22Raise.lean) and [Odd](A211384Track22Odd.lean)
  improve a lower bound of b from t onward to b+1 from t²+1 onward
  if t ≥ 4 and b ≤ t². Delete the smallest prime at a composite base.
  A prime step inherits the bound from the preceding even index.
* At p = 2, if Q₂(x) ≤ b and the bound b already holds from t onward,
  every odd prime deletion of x leaves a cofactor below t.
  [Small](A211384Track22Small.lean) bounds M(x) by the product of
  a(⌊x/2⌋) and the first t terms. [Back](A211384Track22Back.lean)
  uses the tripling bound at the half index to force low quotients
  at x−1 and x−2 too. One of these three indices is a multiple of
  three, contradicting the cofactor bound.

Under the weaker hypothesis of no decrease below n,
[Spacing](A211384Track22Spacing.lean) proves that if 40 ≤ x,
x+4 ≤ y ≤ 2x and 2y < n, then

    Q₃(⌈x/5⌉) ≤ (Q₂(x)Q₂(y))².

Indeed all intermediate doubling quotients are at most Q₂(x)Q₂(y).
Divide two intermediate multiples by three and five and use the
prior comparisons. [Near](A211384Track22Near.lean) and
[NearFactor](A211384Track22NearFactor.lean) show that if 2x < n,
x ≥ max(44,b+4), Q₂(x) ≤ b and Q₃(⌊x/5⌋) > b⁴, there is a composite
y among x−3 through x with

    Q₂(y) ≤ b < Q₂(y−1),   a(y) < (b+1)(a(y)−a(y−1)),   a(y) ≤ b M(y).

With the additional tripling bound at the half indices in Prior.near_factor,
one can require an odd prime deletion of y with cofactor at least t.
A large jump at y still needs to be related to a composite unit step.

### At least three factors at a nearby jump

[Row](A211384Track22Row.lean) extends the weak comparisons below n
to arbitrary positive multipliers u,v with at least one odd. If
x > 1 and uvx < n then

    a(ux)a(vx) ≤ a(uvx)a(x).

Suppose b ≥ 11 is a lower bound on Q₂(x) when x ≥ t and 2x < n.
For odd primes t < p ≤ q and pq < n, [Offset](A211384Track22Offset.lean)
uses x = 4 and multipliers (p−1)/2 and (q±1)/2, choosing the latter
odd. This gives b²a(p−1)a(q−1) < 6a(pq).
[Semi](A211384Track22Semi.lean) concludes b M(pq) < a(pq).

[Three](A211384Track22Three.lean) treats p ≤ t by a separate
tripling estimate. Assume tripling quotients eventually exceed each
fixed bound. For fixed t ≥ 2 and b ≥ 11, [Eventual](A211384Track22Eventual.lean)
proves that at all sufficiently large x with Q₂(x) = b and 2x < n
under the weak comparisons and the lower bound above, some y from
x−3 through x satisfies

    Q₂(y) = b < Q₂(y−1),   a(y) ≤ b M(y),   y = pqr with p,q,r > 1.

The three factors count multiplicity. The threshold depends only on
t and b. This leaves the case of more complicated moduli open.

### Repeated odd prime factors at low doubling quotients

Assume Q₃ tends to infinity. Fix b and let x be odd with
Q₂(x) ≤ b, 2x < n and no decrease below n. The following bounds
are uniform in x and n.

* [Cubes](A211384Track22Cubes.lean) proves that every sufficiently
  large prime p with p² dividing x is 7 modulo 12.
* [High](A211384Track22High.lean) bounds the **whole prime power**
  p^k in terms of b whenever k ≥ 3 and p^k divides x.

Every divisor of x greater than one inherits the doubling bound.
At a prime power p^j with j ≥ 2 the modulus is a(p^(j−1)).
[PowerBack](A211384Track22PowerBack.lean) transfers the doubling
bound to p^j−1 as soon as Q₃(p^(j−1)) > b.
[Neighbor](A211384Track22Neighbor.lean) gives a contradiction for
sufficiently large p using the spacing of low quotients.

For p ≡ 1 modulo 4 divide p²−1 by the odd integer (p+1)/2 to get
2(p−1). For p ≡ 11 modulo 12 divide it by 3(p−1)/2 to get 2(p+1)/3.
Both indices are close enough to p. For p ≡ 7 modulo 12 and p³
dividing x, [Split](A211384Track22Split.lean) instead divides p³−1
by 3(p−1)/2, giving 2(p²+p+1)/3 close to p².

For k ≥ 4 take the largest multiple j of four at most k.
[Four](A211384Track22Four.lean) obtains two low indices near
p^j/3 and p^j/5 from divisors of p^j−1, using p^(j−1) directly
when p equals the denominator. This bounds a tripling quotient and
hence p^(j−1). Finally k ≤ 3(j−1).

### The remaining prime square class and the tripling theorem

For the same odd x, every sufficiently large p with p² dividing x
must satisfy **p ≡ 127 modulo 192**. Write p+1 = ku with k the
exact power of two and u odd. As p ≡ 7 modulo 12, both (p−1)/2 and
(p−1)/6 are odd, and the three indices

    2(p+1),   6(p+1),   k(p−1)/3

inherit the bound from p²−1 by deleting odd factors. [Sixteen](A211384Track22Sixteen.lean)
compares the third with p or the first to exclude k = 4 and 8.
[SixtyFour](A211384Track22SixtyFour.lean) compares it with the second
to exclude k = 16 and 32. This gives 64 dividing p+1, as claimed.

[SuperBridge](A211384Track22SuperBridge.lean) supplies the tripling
growth hypothesis in all these applications. It proves equality of
the two array definitions by induction, then applies
[SuperGrowth.above_two](A211384Super.lean) at scale three.
Theorems eventual_three_factors, eventual_square_class and
eventual_power_bound require no additional growth assumption.
They still require the stated prior comparisons and quotient bounds.

To build this optional bridge, use Lean and Mathlib 4.36.0 instead
of 4.33.1 for the core loop above. Run these two commands in the
same output directory with both that directory and the Mathlib
build on LEAN_PATH, keeping src set to the research directory.

```sh
lean --root="$src" -o A211384Super.olean "$src/A211384Super.lean"
lean --root="$src" -o A211384Track22SuperBridge.olean "$src/A211384Track22SuperBridge.lean"
```

### Three distinct prime divisors at every sufficiently large low jump

For each fixed b, assume 2x < n, no decrease below n and Q₂(x) ≤ b.
For all sufficiently large x there is some y in x−3 through x with

    Q₂(y) ≤ b < Q₂(y−1),   a(y) ≤ b M(y),

and **at least three distinct prime divisors**. This also holds at
y = x if the bound a(x) ≤ b M(x) is given, with the assertion about
Q₂(y−1) omitted. No prior lower bound on Q₂ is needed.
See [Distinct](A211384Track22Distinct.lean) and
[SuperBridge](A211384Track22SuperBridge.lean).

For y = pqz with only two distinct primes p < q, the two terms
at pz and qz suffice to form M(y). Both are divisible by a(z).
[Cost](A211384Track22Cost.lean) gives

    a(2y)a(z) ≤ b² a(pz)a(qz).

* When both primes are odd, [Flank](A211384Track22Flank.lean)
  chooses s odd and k with 2s ≥ 3p, 2k ≥ q and sk ≤ pq,
  exchanging the primes if needed. The prior product bound at
  base 2z, with Q₂(z) ≤ max(b,3), bounds Q₃(pz).
  [OddCost](A211384Track22OddCost.lean) then bounds qz too.
* At p = 2 put t = ⌈qz/3⌉. For qz ≥ 9, applying the product
  bound with both multipliers three at t yields
  a(qz)a(z) ≤ b² a(2z)a(t). For q ≥ 7 and z ≥ 20,
  [Third](A211384Track22Third.lean) gives a((q−2)z) ≤ b⁴ a(t),
  using odd multipliers 2q−1 and q−2. The ratio of indices
  is at least 25/12. For q = 5 take v = ⌈5z/6⌉ and use
  a(2v)a(5v) ≤ a(10v)a(v) to get a(5v) ≤ b⁴ a(2z).
  For q = 3 one gets a(5z) ≤ b⁴ a(2z) directly.
  [FiveCost](A211384Track22FiveCost.lean) and
  [EvenCost](A211384Track22EvenCost.lean) apply growth above two.
  Small z is handled separately by tripling at qz.
* [BoundPair](A211384Track22BoundPair.lean) combines these bounds
  and treats powers of a single prime using their exact modulus.

In the square case above, [DoubleStep](A211384Track22DoubleStep.lean)
uses 3 dividing 2p+1 to show that for any fixed c, sufficiently large
p has c a(2p+1) < a(2p+2). Otherwise division by three would give
a low quotient too close to p. Since Q₂(2p+2) ≤ b, the result above
shows that **p+1 has two distinct odd prime factors**, and that
a(2p+2) = M(2p+2). See [Successor](A211384Track22Successor.lean).
These thresholds are existential. The results leave open jumps at
indices with three or more distinct prime factors.

### Excluding the families 3qr and 5qr from large low jumps

Take distinct primes p < q < r with p = 3 or 5 and put y = pqr.
For fixed b, **r is bounded** whenever 2y < n, no decrease occurs
below n, Q₂(y) ≤ b and a(y) ≤ b M(y). See eventual_three_qr and
eventual_five_qr in [SuperBridge](A211384Track22SuperBridge.lean).
The bound allows q to grow with r.

Write F(x) = Q_p(x). [TripleCost](A211384Track22TripleCost.lean)
uses M(y) dividing F(q)F(r)a(qr) to get F(qr) ≤ b F(q)F(r).
Odd deletions give low doubling quotients at q, r, pq and pr.
The two interval arguments yield, for d = b⁵ or b³ respectively,

    F(r)² ≤ d F(qr),     F(q)² ≤ d F(r).

The first holds for all sufficiently large r. The second needs q
sufficiently large. If q is bounded, F(q) is bounded directly.
Consequently F(r) ≤ db F(q), forcing both quotients to be bounded,
contrary to growth at scale p for sufficiently large r.

* For p = 3, [Placement](A211384Track22Placement.lean) and
  [Amplify](A211384Track22Amplify.lean) place two disjoint doubling
  intervals inside [t,6t], for (x,t) equal to (r,qr) or (q,r).
  Each costs at least F(x)/b² by comparison with an odd multiple of
  an index near 3x/2. The whole interval costs at most b F(t).
  [NearTriple](A211384Track22NearTriple.lean) uses spacing to reduce
  the close cases to r = 3q ± 2. The lower case uses the low quotient
  at r−1 and the fact that 5 does not divide q for q large.
* For p = 5, [FiveTransfer](A211384Track22FiveTransfer.lean) uses
  two consecutive triplings starting at mu, with 5x ≤ 3u, u ≤ 2x,
  t ≤ mu and 9mu ≤ 10t. [FivePlace](A211384Track22FivePlace.lean)
  rounds m and u. [FiveSpace](A211384Track22FiveSpace.lean) excludes
  2q < r ≤ 5q/2 by taking the low predecessor of r or 5r,
  whichever is one modulo three, and dividing by three.

This eliminates these two families under the stated bounds.
The general first decrease need not have bounded quotients.

### Forcing and locating a failure of the original rounding inequality

Write X = a(z), Y = a(z−1), G and T as in the original test.
For r = p or q let U = Q_r(z−1), K = M(rz)/X and D = lcm(G,K).
Put R = (⌊U/D⌋+1)D−K. By [Grid](A211384Track22Grid.lean), the
rounded quotient at a proposed bound B > 0 is at most U exactly when
a(rz−1) < RB. If both sides satisfy this cutoff and TX ≤ GY, the
original test fails. The strictness comes from the term G a(pq).

* [Room](A211384Track22Room.lean) gives failure at z for every
  positive divisor if T M(z) ≤ (G−T)Y and each interior increase
  a(rz−1)−a(r(z−1)) is strictly less than R(Y+2)−UY.
* [Space](A211384Track22Space.lean) applies the cutoff at
  B = a(i−1)+2+(z−i) for any 1 < i ≤ z. For prime z ≥ 5 the
  preceding even index i = z−1 uses B = a(z−2)+3 and
  T ≤ (G−T)Y. These are sufficient conditions. Establishing them
  or finding another witness in every case remains open.
* [EvenSteps](A211384Track22EvenSteps.lean) shows a failed test
  for d = 1 forces i = z or i = z−1 even with a(z) = a(i)+1.
  The argument uses the increase of at least three between consecutive
  even indices. For any divisor d of a(i), failure requires
  d > ⌊z/2⌋−⌊i/2⌋.
* [Distance](A211384Track22Distance.lean) and
  [Local](A211384Track22Local.lean) strengthen this for every m > 1.
  If the interval [i−1,z] contains consecutive multiples of m, then
  d+m > a(m). In particular if d ≤ a(m) and 2m ≤ a(m), failure
  requires z−i+2 < 4m.

### Odd multiples of three with arbitrary factorization

For every fixed b,c, at all sufficiently large odd y divisible by 3,
if 2y < n, Prior n and Q₂(y) ≤ b, then

    c M(y) < a(y),     Q₂(y−1) ≤ Q₂(y).

[OddTriple](A211384Track22OddTriple.lean) and
[SuperBridge](A211384Track22SuperBridge.lean) give both conclusions
for the actual sequence, with no bound on the number of factors or
on the power of 3 in y. The second conclusion follows using c = b+1
and the greedy bound at y.

Here is the argument for the first conclusion. Increase b to include c.
Write y = 3x and F(t) = Q₃(t). List the distinct d = x/r in increasing
order for prime divisors r ≠ 3 of x. [DeletionList](A211384Track22DeletionList.lean)
shows that a(y) ≤ b M(y) implies F(x) ≤ b ∏ F(d) over this list.
Deleting 3 itself gives x, so this works even if 3 divides x.

* [DeleteGap](A211384Track22DeleteGap.lean) and
  [SquareChain](A211384Track22SquareChain.lean) give a constant D
  depending on b with F(d)² ≤ D F(e) whenever d < e on the list
  extended by x. When d,e have a common cofactor greater than one,
  spacing excludes 2d < e ≤ 6d by comparing 3d and e. The case
  of two primes uses the earlier tripling result. Multiplying the
  inequalities and cancelling gives F(d₁) ≤ b D^m for a nonempty
  list of length m.
* The m−1 other primes all divide d₁. [Supports](A211384Track22Supports.lean)
  and [Many](A211384Track22Many.lean) remove these primes in turn.
  Above a fixed threshold, adjoining each one multiplies F by more
  than D². When m is large enough, retaining half the primes already
  puts the argument above that threshold and the rest force
  F(d₁) > b D^m. This bounds m.
* Tripling growth now bounds d₁. Apply the same product cancellation
  after absorbing F(d₁) into b to bound d₂, if present. Then x ≤ d₁d₂.
  [ThreeAll](A211384Track22ThreeAll.lean) also handles zero or one
  deletion by bounding F(x) directly.

The threshold depends on the fixed quotient bounds. This argument
does not exclude unbounded doubling quotients at a first decrease.

### Extending the bound to all odd multiples of five

[FiveAll](A211384Track22FiveAll.lean) and SuperBridge extend both
conclusions to odd y divisible by **three or five**. The common
theorem AboveTwo.deletion_size takes a prime p ≥ 3 and an upper
bound D in the square inequalities on the ordered list, together
with the individual deletion bounds at every divisor.

For the new case write y = 5x with 3 ∤ x. The main issue is the
possibility of prime divisors 7 ≤ q < r of x with 2q < r ≤ 5q/2.
Write x = qrt. If q is sufficiently large then spacing at the primes
and their multiples by 5 rules this out. If q is bounded and qt is
large, [Smooth](A211384Track22Smooth.lean) gives an arbitrarily
large prime s dividing t, using the bound on powers of exponent
at least three. Apply spacing at qs, rs, 5qs, 5rs instead. The
earlier bound at 5rs gives a low predecessor even though 5rs
has three prime factors. This gives 5q < 2r for large qt in
[FiveRatio](A211384Track22FiveRatio.lean). Now rt is either within
three of 5qt or greater than 10qt, and both placements suffice in
[FiveLinks](A211384Track22FiveLinks.lean).

### Residues and jumps at 7qr

Fix b and assume Prior n and 2y < n. For all sufficiently large odd
y with Q₂(y) ≤ b, [Residues](A211384Track22Residues.lean) shows

* if 3 divides y, then 5 divides neither y nor y−1,
* if y = 5x, then every divisor of x is 1 modulo 3, and 7 divides
  neither y nor y−1.

Indeed a low predecessor is available in both cases. Distinct fixed
odd divisors p < q < 2p of y or its predecessor would give two
low quotients within the forbidden spacing range. At y = 5x this
forces x ≡ 1 modulo 3. The same applies to each sufficiently large
divisor d of x. If d is small then its complementary divisor is
large, which gives the same congruence.

[SevenQR](A211384Track22SevenQR.lean) excludes every sufficiently
large jump at y = 7qr with primes 7 < q < r, Q₂(y) ≤ b and
a(y) ≤ b M(y). Write F = Q₇ and U = qr.

1. [SevenBound](A211384Track22SevenBound.lean) disposes of bounded q.
   Three disjoint copies of each of two doubling quotients give
   F(r)³ ≤ b⁵ F(U)². The modulus gives F(U) ≤ b F(q) F(r), so F(r)
   and then r are bounded.
2. If q ≥ 320, [GainSeven](A211384Track22GainSeven.lean) gives
   Q₂(d)⁴ ≤ b² F(U) for 1 < d ≤ 4r. Two doubling intervals
   straddling U first give a tripling bound. Scaling it by three
   leaves room for a doubling interval on either side. This gives
   F(r) ≤ b⁵ F(q) and Q₂(2r)² ≤ b⁴ F(q).
3. Spacing forces r ≥ 2q+3. If 2r ≤ 7q, two more doubling intervals
   after 7q give a(r)F(q) ≤ b³ F(r)a(q).
   [SevenNear](A211384Track22SevenNear.lean) combines the bounds to
   obtain F(q) ≤ b²². If 7q < 2r, spacing forces r close to 7q or
   r ≥ 14q. In both cases [SevenAway](A211384Track22SevenAway.lean)
   transfers a fourfold quotient into [r,6r], giving
   a(14r) ≤ b⁷ a(6r). Growth above dilation two bounds r.

### Fixed bases and simultaneous quotient equalities

Given any decrease below n, [WeakChoice](A211384Track22WeakChoice.lean)
selects the first nonincrease after product 12 with the largest predicted
term. Order the primes p ≤ q. For every k, if its base z ≤ k then

    qz < weakCap(k),   pqz < weakCap(k)².

[WeakFinite](A211384Track22WeakFinite.lean) defines the bound explicitly.
For p ≤ 32 use the earlier strict lower bounds and compare each prime
deletion of qz with z. For p,q ≥ 32 choose multipliers u,v at base 16z
covering pz and qz, with u odd and 4uv(16z) ≤ pqz. The earlier product
comparison gives Q₃(uv(16z)) ≤ Q₁₆(z). The bound is large even for small k.

Now allow earlier equalities. For any fixed k,t consider a first strict
decrease with the largest predicted term and z ≤ k. At all sufficiently
large products the following hold.

* [OddFinite](A211384Track22OddFinite.lean) forces p = 2. For p ≥ 3
  use tripling growth, directly for p ≤ 32 and after the same reduction
  to base 16z otherwise.
* [FlatJump](A211384Track22FlatJump.lean) and
  [SharedPeak](A211384Track22SharedPeak.lean) force an earlier y with
  2y < pqz and a threshold u ≥ max(t,2). Put c = Q₂(y). Then

      c ≤ a(2k),   c < Q₂(y−1),   a(y) ≤ c M(y).

  At least three distinct primes r divide y with y/r ≥ u. **Every**
  odd divisor s of y with y/s ≥ u gives Q₂(y/s) = c. Thus at least
  two different odd prime deletions give exact equality at the same
  product. If y is odd, neither 3 nor 5 divides it.
* [ThirdLarge](A211384Track22ThirdLarge.lean) absorbs the terms of
  small cofactors into a fixed product. If only two primes p,q have
  large cofactors at y = pqx, then M(y) divides that product times
  Q_p(x)a(qx), contradicting the earlier pair bound for large y.
  [LowFloor](A211384Track22LowFloor.lean) chooses the threshold u so
  that Q₂ ≥ c from u onward below the first decrease, with a witness
  sufficiently far beyond u to apply this argument. The threshold can
  depend on the witness. The bound on the first product is uniform
  in k,t.

The earlier equalities alone do not imply a unit step. The case of
unbounded bases also remains open.

### A uniform bound on prime factor count at odd indices

Fix b and suppose 1 < x, x odd, 2x < n, Prior n and Q₂(x) ≤ b.
There exist thresholds t,w depending only on b such that

    x = m d ∏ p,      m ≤ w,

where all prime factors of m are below t, the product has at most
**39 distinct primes** at least t, and d is 1 or one of those primes.
[BoundedPart](A211384Track22BoundedPart.lean) and
[SuperBridge](A211384Track22SuperBridge.lean) give this result and a
uniform bound counting multiplicities. No jump assumption is required.

Here is the key obstruction. Let p < q < r < s be large prime divisors
of x. Suppose four more prime divisors i,j,k,l satisfy

    10p ≤ i,   3i ≤ j,   20j ≤ k,   3k ≤ l,   6l ≤ q.

Then Y = pqrs cannot be 1 modulo 15.

1. Otherwise a(Y) ≤ b M(Y). Indeed a larger value would force Q₂(Y−1)
   ≤ b, contradicting spacing after division by 3 and 5.
2. Put D = max Q₂(z) for 2 ≤ z ≤ prs. Apply
   [TwoCenters](A211384Track22TwoCenters.lean) at irs and jrs,
   then krs and lrs, to get D⁴ ≤ b⁶ Q₂(2lrs). Each application
   transfers a tripling interval across a bounded doubling interval.
3. Write h = floor(log₂ p) ≥ 4, U = qrs. Transfer Q₂(2lrs) to h
   disjoint doubling intervals inside [U,2Y]. The three other
   deletions give the second bound by dyadic chaining up to p.

       Q₂(2lrs)^h ≤ b Q_p(U),     Q_p(U) ≤ b D^(3(h+1)).

   Thus D^(h−3) ≤ b^(6h+2), implying D ≤ b²⁶. Tripling growth rules
   this out for sufficiently large prs. See
   [DyadicGap](A211384Track22DyadicGap.lean) and
   [FourPlace](A211384Track22FourPlace.lean).
4. With at least three large primes, each successive one exceeds twice
   the preceding one. Multiply both by a third prime before using
   spacing. Given 19 primes in one residue class, take positions
   1, 5, 7, 12, 14, 17, 18 and 19. They have the required separations
   and Y is 1 modulo 15.
5. No large prime or product of two such primes dividing x can be
   1 modulo 15, by step 1 and the bound for two distinct prime factors.
   The classes 4,11,14 give at most one each. The pairs {2,8} and
   {7,13} each give at most 18 since inverse classes cannot coexist.
   Thus the count is at most 39. Two large repeated primes would
   have squares 4 modulo 15 and the product of the squares would
   again be impossible. The earlier prime power bound controls m.

Even x and unbounded b are outside this conclusion.

### A bound for the least prime at all squarefree triples

Let p < q < r be primes, Y = pqr, and assume Prior n, 2Y < n,
Q₂(Y) ≤ b and a(Y) ≤ c M(Y). [TriBound](A211384Track22TriBound.lean)
bounds **p by a function of b,c only**. Thus for sufficiently large
p even without the last assumption, Q₂(Y−1) ≤ Q₂(Y).

Write B = b+c, S = pq, T = pr and U = qr. The three pairs are low
by odd deletion and spacing gives 2S < T and 2T < U for large p.
Two of the primes agree modulo 3, so some pair H is 1 modulo 3.
The low predecessor of H gives another low index (H−1)/3.

Let D,E be the maxima of Q₂ starting at index 2 through
min(⌊S/10000⌋,⌊T/100000⌋) and ⌊T/100000⌋ respectively.
[TriPrime](A211384Track22TriPrime.lean) uses the four low indices
to give one of the following at source indices z,w ≤ U.

1. (DE)² ≤ B⁵ Q₃(z).
2. D⁴ ≤ B⁵ Q₃(z) and E⁴ ≤ B³ Q₅(w).
3. (DE)¹² ≤ B³⁰ Q₅(z)⁵.

The last case handles H = S, T > 10S, U < 2.1T. Two odd multiples
of indices from [0.51S,0.65S] give disjoint intervals in [T,2U].
The gap U−2T ≥ r absorbs rounding. Place extra copies of E just
before T and after 2U.

Take t ≥ 300 with 56t+40 ≤ floor(log₂ p) ≤ 56t+96. Bound Q_p(U)
by B Q_p(q) Q_p(r). Dyadic chaining bounds the last two factors
together by (DE)^(56t+96) times two quotients at scale 300001.
[TriTransfer](A211384Track22TriTransfer.lean) fits both quotients
inside [U,600002²U]. The rest of [U,pU] admits 35t copies of Q₃(z)
or 24t copies of Q₅(w). The endpoint factors cancel. In all three
cases [TriCancel](A211384Track22TriCancel.lean) gives DE ≤ B²⁵⁰,
contradicting tripling growth for sufficiently large p.

This leaves bounded least primes and additional prime factors open.

### A first comparison in a bounded range of ratios

Consider the stronger comparison a(x)a(y) ≤ a(w)a(z) for
z ≥ 2, x ≥ 2z, y ≥ 3z and xy ≤ wz. Write RectBefore n if
these comparisons hold for w < n. Any decrease below n yields
a failure of this comparison, with x = pz and y = qz in one
order. The converse has not been shown.

[FirstRect](A211384Track22FirstRect.lean) gives a first failure
with x ≤ y, x < 4z, y < 9z, and y < 4z if x ≥ 3z. In particular

    (w−1)z < xy ≤ wz,    6z ≤ w ≤ 27z.

To see this, choose w least. If x ≥ 4z then the comparison
at (2z,y,z,2y) holds, so (x,2y,2z,w) must fail. Similarly
use the reversed order if x ≥ 3z and y ≥ 4z, and use
(x,3z,z,3x) if y ≥ 9z. The base increases at each reduction.
[RectRatio](A211384Track22RectRatio.lean) gives Q₂(u)² ≥ Q₃(t)
whenever t ≥ 2, 6t ≤ u and 2u < w. Thus every fixed upper
bound on Q₂(u) bounds u in this range.

[RectStep](A211384Track22RectStep.lean) gives the strict inequalities

    a(w)a(x−1) < a(w−3)a(x)    if 2z < x,
    a(w)a(y−1) < a(w−2)a(y)    if 3z < y.

Assume z ≥ 3. Put v = max(2(z−1),x−4).
[RectBack](A211384Track22RectBack.lean) proves v(y−3) ≤ (w−6)(z−1).
If 1 < i ≤ z, d divides a(i) and the step at i exceeds one, then
for B = proposal a i d z, [RectCost](A211384Track22RectCost.lean) gives

    (a(v)a(y−3) + 8a(z−1))B < a(x)a(y)a(z−1).

The 8 comes from two increases between multiples of 2 plus the
remaining two steps. Failure gives a unit step at i. Like the
original rounding test, this does not yet force such a failure.

### Low doubling quotients at 11qr

Suppose Y = pqr for primes 11 ≤ p < q < r, Prior n, 2Y < n,
Q₂(Y) ≤ b and a(Y) ≤ c M(Y). Set B = b+c.

* For any k ≥ q, [FixSmall](A211384Track22FixSmall.lean) bounds
  r in terms of b,c,k. A comparison based at 2r gives a z with
  qr ≤ z ≤ 3Y/4 and a(2Y) ≤ B³ Q_p(q) a(z). Now bound Q_p(q)
  by a(k²) and use growth at scale 8/3.
* At p = 11, [FixElevenQR](A211384Track22FixElevenQR.lean)
  bounds r in terms of **b,c alone**. For sufficiently large q
  the spacing and predecessor tests in [FixGap](A211384Track22FixGap.lean)
  imply either r ≥ 9q or 11q ≤ 4r ≤ 16q. In the first case
  [FixAway](A211384Track22FixAway.lean) gives
  a(22r) ≤ B⁸ a(9r). In the second,
  [FixClose](A211384Track22FixClose.lean) gives Q₃(q) ≤ B⁹
  using Q₂(d)⁵ ≤ B² Q₂₂(qr) for d ≥ 2 and 1000d ≤ qr.
  Both contradict growth above dilation two for large q.

This still assumes a fixed upper bound on the doubling quotient
and a fixed upper bound on the greedy multiplier.

### Low doubling quotients at 13qr

Under the same hypotheses with p = 13, [FixThirteenQR](A211384Track22FixThirteenQR.lean)
bounds r in terms of b,c. Again set B = b+c. At large q spacing
and the predecessor test give 2q+3 ≤ r.

* [FixSquare](A211384Track22FixSquare.lean) uses two tripling
  quotients at z and 3z, for z = ⌈13x/8⌉ with x equal to q or r.
  The comparison across the low quotient at 13x and a second
  placement at qr give the square bound for the 13-fold quotient.
* For 3q ≤ r, [FixThirteenAway](A211384Track22FixThirteenAway.lean)
  gives a(26r) ≤ B⁸ a(12r). For 2q+3 ≤ r ≤ 3q,
  [FixThirteenClose](A211384Track22FixThirteenClose.lean)
  gives Q₃(q) ≤ B¹⁰. As before, growth at scales above two
  excludes both inequalities once q is large.

### Low doubling quotients at 17qr

For p = 17, [FixSeventeenSquare](A211384Track22FixSeventeenSquare.lean)
gives Q₁₇(x)² ≤ B⁵ Q₁₇(qr) for x = q,r and q ≥ 10000.
Combining this with the modulus bound gives both Q₁₇(r) ≤ B⁶ Q₁₇(q)
and the reverse inequality with q,r exchanged. The two ranges
3q ≤ r and 2q+3 ≤ r ≤ 3q give a(34r) ≤ B⁸ a(16r) and Q₃(q) ≤ B¹⁰,
respectively. Hence [FixSeventeenQR](A211384Track22FixSeventeenQR.lean)
bounds r uniformly under the same hypotheses as at 11 and 13.

### Bounded doubling quotients for all products of three odd primes

For every fixed b,c, all sufficiently large Y = pqr with p,q,r
**any odd primes**, allowing repetitions, satisfy

    Prior n, 2Y < n, Q₂(Y) ≤ b  ⇒  c M(Y) < a(Y).

In particular Q₂(Y−1) ≤ Q₂(Y) for large such Y. This follows from
[FixTriple](A211384Track22FixTriple.lean) and [SuperBridge](A211384Track22SuperBridge.lean).
Products with at most two distinct prime factors were covered above.
For distinct p < q < r use the cases through 13 above and
[FixAllQR](A211384Track22FixAllQR.lean) for p ≥ 17.

Here is the main comparison, assuming a(Y) ≤ c M(Y). Set B = b+c.
By [TriBound](A211384Track22TriBound.lean), p is bounded. By
[FixSmall](A211384Track22FixSmall.lean) it suffices to handle q ≥ 1000p².
Choose k and 3 ≤ m ≤ 5 so that

    5·2^k ≤ p ≤ 2m·2^k,    3m·2^k < 2p.

[FixAllSquare](A211384Track22FixAllSquare.lean) proves
Q_p(r) ≤ B^(2k+5) Q_p(q). The proof covers the p-fold interval
by doubling intervals and one final m-fold interval. With U = qr,
[FixLast](A211384Track22FixLast.lean) transfers two copies of the
last quotient across the low quotient at U. [FixPack](A211384Track22FixPack.lean)
and [FixFit](A211384Track22FixFit.lean) fit the remaining doubled
comparisons below 2pU. Then apply Q_p(U) ≤ B Q_p(q) Q_p(r).

* For 2q+3 ≤ r ≤ 3q, [FixAllClose](A211384Track22FixAllClose.lean)
  gives Q₃(q) ≤ B^(2k+9).
* For 3q ≤ r, [FixAllAway](A211384Track22FixAllAway.lean) gives
  a(2pr) ≤ B^(2k+7) a(z) with r ≤ z and 51z ≤ 50pr.

Spacing and the predecessor test cover the smaller r. Growth at
scales above two finishes the argument since k is bounded.
No conclusion about unbounded Q₂ or the full descent follows yet.

### A single combined threshold for the original rounding test

At a first decrease put X = a(z), Y = a(z−1) and write P = a(p(z−1)),
R = a(q(z−1)), U = a(pz−1), V = a(qz−1), K = M(pz)/X, D = M(qz)/X.
Let L denote the left side of the original rounding inequality, and set

    F(t) = T(U+Kt)(V+Dt).

[Bend](A211384Track22Bend.lean) and [BendCost](A211384Track22BendCost.lean)
show that F(t)/t is bounded on any positive interval by its endpoint
values, by comparing KDXt with UV. The original test at X gives
LX ≤ F(X). Put B = proposal a i d z and C = Y+M(z). Then

* If F(B) < LB and F(C) < LC, the original test fails at B,
  so i is a unit step when 1 < i ≤ z and d divides a(i).
  See [BendBase](A211384Track22BendBase.lean).
* If both side terms exceed their greedy moduli, **F(B) < LB alone
  suffices**. Indeed KX ≤ U and DX ≤ V, so for B ≤ X the lower
  endpoint alone bounds F(X)/X. See [BendSingle](A211384Track22BendSingle.lean).

[BendShare](A211384Track22BendShare.lean) gives a simpler sufficient
condition at t ≥ Y, writing E(t) = U−P+Kt and J(t) = V−R+Dt.

    E(t)/P + J(t)/R ≤ (G−T)/G.

This allows either interior increase to consume most of the available
difference. With both side terms above their moduli, the condition
at t = Y+2 forces a failed test at z **for every positive d**.
[BendFail](A211384Track22BendFail.lean) gives the same conclusion
without the modulus hypothesis if the condition holds at both Y+2
and C. For a prime base z ≥ 5, [BendEven](A211384Track22BendEven.lean)
gives a test at z−1 with t = a(z−2)+3, replacing the right side
by 1−T Y X/(G t²). These upper bounds remain hypotheses.

### An explicit size bound from indices one above a multiple

Take a first nonincrease after product 12 with 3 ≤ z and p ≤ q.
[OffsetKLeast](A211384Track22OffsetKLeast.lean) gives

    p³ < 64(2z+1)^(2z).

Indeed p < 4(t−1)t if t = kz+1, k > 1, and t is prime, or k is
even and t a product of two primes. Otherwise for t = 2z+1 there
is a prime divisor r with r³ ≤ t. Two of the z+1 powers
1,r,…,r^z coincide modulo 2z since they occupy odd residues.
Cancel the smaller power to get r^d ≡ 1 modulo 2z with 1 ≤ d ≤ z.
The bound applied to that prime power suffices.

For any t = kz+1 with k > 1, 6kt ≤ p and 4kzt ≤ q,
[OffsetKTransfer](A211384Track22OffsetKTransfer.lean) uses every u > 1
dividing t. With g = gcd(Q_k(z),Q_u(z)), it gives

    a(kz) < g(a(t)−a(kz)),    a(t) ≤ g M(t).

When k = 2m and one such g is 1, a(t) = M(t) > 2a(kz), and
t has at least three distinct prime factors. If t has fewer than
three distinct prime factors then t = rsx with primes r < s,
1 < x < mz and G(r,s,x) < g for **all** these u. A smaller gcd
alone does not imply an earlier decrease.

At a first strict decrease with earlier equalities allowed,
[OffsetKFlat](A211384Track22OffsetKFlat.lean) shows a(t) ≤ a(kz)+a(z)
forces Q_k(dz) = Q_k(z) for every d dividing ijt for some odd
i,j > 1. If t is prime then a(t) < G(p,q,z). If 2H ≤ G then
a(t) = M(t) > 2a(kz). The same bounds on k,p,q,t apply.

### A jump by a factor above 27 if the original test still passes

Use the single shared bound E(B)/P + J(B)/R ≤ (G−T)/G at B = Y+2.
[BendPower](A211384Track22BendPower.lean) shows that some earlier
test fails if and only if the two side terms do not both equal their
moduli. In that case the test at z fails for every positive divisor.
This covers all prime powers z = r^(k+2) at a Peak. Indeed the two
resets are then incompatible. No upper bound on M(z) is required.

If the test at z passes for d = 1, both sides equal their moduli.
[BendJoint](A211384Track22BendJoint.lean) gives

    4 G³ B² < (G−T)² T X Y.

Use 4(KB)(DB)PR ≤ (E(B)R+PJ(B))² and the earlier comparison
GPR < T KD X Y. Since 27(G−T)²T ≤ 4G³ this forces
**X > 27Y**. See [BendFactor](A211384Track22BendFactor.lean).

Consequently a(z), a(pz), a(qz) all equal their greedy moduli,
and z cannot be semiprime. If all earlier comparisons after
product 12 are strict then z has at least three distinct prime
factors by [BendLarge](A211384Track22BendLarge.lean). Neither
these simultaneous jumps nor a violation of the shared bound
have been ruled out in general.

### An earlier odd jump forced by an even triple

Let Y = 2pq with 3 ≤ p < q prime. Fix b,c,d, and assume Prior n,
2Y < n, Q₂(Y) ≤ b, a(Y) ≤ c M(Y). For all sufficiently large q,
[EvenLowReset](A211384Track22EvenLowReset.lean) gives q ≡ 1 modulo 3,
q ≢ 3 modulo 5 and, at y = 2q−1,

    Q₂(y) ≤ b < Q₂(y−1),     d a(y−1) < a(y) = M(y).

Moreover y is coprime to 15 with at least three distinct prime
factors and at least four counting multiplicity. This transfers
the bounded-quotient jump to an earlier odd index.

[EvenLowBound](A211384Track22EvenLowBound.lean) first rules out
bounded p, then proves that a(2q)/a(2q−2) exceeds any fixed bound.
If this ratio were bounded, the two comparisons at ⌊2q/3⌋ and ⌊6q/5⌋
in [EvenLowSquare](A211384Track22EvenLowSquare.lean) would bound
Q₂(q)² by a constant times Q₃(4q). Transfer the latter to [pq,4pq]
and use the modulus to bound Q₂(q) by a constant times Q₂(p).
Spacing gives 5p ≤ 2q. An odd k with 10q ≤ 7kp and kp ≤ 2q
bounds a(kp) by a constant times a(⌊2q/3⌋), contradicting growth
at scale 15/7. The low predecessor at 2q then yields the claim.

### What must survive if the test passes under the shared bound

At a Peak with z ≥ 3 and the shared bound at Y+2, suppose even
the test with i = z and d = 1 passes. In addition to X > 27Y,
[BendBoth](A211384Track22BendBoth.lean) gives

    a(pz) > 4a(pz−1),     a(qz) > 4a(qz−1).

For composite z, the gcd of H(p,r,z/r) over primes r dividing z
other than p equals one by [BendMeet](A211384Track22BendMeet.lean).
Indeed K(p,z) is the lcm of Q_p(x)/G(p,r,x) over z = rx. Each of
these times H(p,r,x) equals Q_p(z) = K(p,z). The q side is identical.

Write D(z) for Q_p(z)/gcd(Q_p(z),Q_p(qz)), the reduced denominator
of Q_p(qz)/Q_p(z). For each prime t dividing D(z), there is a prime
deletion z = rx with r ≠ p, x > 1, t not dividing Q_r(px), and

    t^k G(p,r,x) divides Q_p(x) whenever t^k divides Q_p(z).

[BendSplit](A211384Track22BendSplit.lean) gives either separate
deletions r ≠ s for p ≠ q or one working on both sides. In the
common case [BendCarry](A211384Track22BendCarry.lean) gives
t^k dividing D(x) whenever t^k divides D(z). Indeed D(z) divides
Q_r(px)Q_r(qx)D(x). This implies Q_p(x) < Q_p(qx) and
Q_q(x) < Q_q(px) by minimality of the decrease. The reduced
denominator persists despite a strict increase at the smaller base.

### Bounding the least prime at a product of four distinct primes

Let p < q < r < s be primes and Y = pqrs. For fixed b,c assume
Prior n, 2Y < n, Q₂(Y) ≤ b and a(Y) ≤ c M(Y).
[FourOddLeast](A211384Track22FourOddLeast.lean) and
[SuperBridge](A211384Track22SuperBridge.lean) bound p in terms
of b,c alone. This leaves the case of bounded p open.

Suppose p is sufficiently large. Write B = b+c, T = qrs, and D for
the largest Q₂(d) over 2 ≤ d ≤ T. Choose k ≥ 2000 with

    2^(304k+28) ≤ p ≤ 2^(304k+332).

By [FourOddBuild](A211384Track22FourOddBuild.lean), the low quotients
at divisors and their predecessors give the spacing in
[FourOddCenters](A211384Track22FourOddCenters.lean). This bounds
Q₁₆(d), Q₉(d) and Q₅(d) by B⁴D for 400000d at most pqr, pqs
and prs, respectively. The corresponding costs in the bound
Q_p(T) ≤ B Q_p(qr) Q_p(qs) Q_p(rs) are at most 76k, 96k and
131k copies of B⁴D together with three endpoint quotients.
[FourOddReserve](A211384Track22FourOddReserve.lean) fits these
endpoints and 304k−1000 copies of D into the lower bound. Hence

    D^(304k−1000) ≤ B (B⁴D)^(303k).

This gives D ≤ B^2500, contradicting tripling growth for large T.

[FourOddTwoLeast](A211384Track22FourOddTwoLeast.lean) gives the
same type of bound for every Y with exactly three distinct prime
factors p < q < r, **allowing arbitrary multiplicities**. Writing
Y = pqrx, the two quotients Q_p(rx) and Q_p(qx) suffice in the
modulus estimate. The argument only needs the low doubling quotients
at prx and qrx and their separation 2prx ≤ qrx for p large.

### A prime in a reduced denominator for the first time

Assume a Peak at p,q,z with z ≥ 3, the shared bound at Y+2
and a passing test at z for d = 1. Write D(p,q,z) for the
denominator D(z) above. Take any prime t dividing it. By
[PrimeSide](A211384Track22PrimeSide.lean) there are factorizations
z = ux = vy with u,v > 1, p not dividing u, q not dividing v and

    t divides a(px)/M(px) and a(qy)/M(qy),
    t divides neither Q_u(px) nor Q_v(qy).

Choose a least divisor of pz with the full power of t in a(pz).
Its proper divisors cannot supply that power, forcing t into the
greedy multiplier. It cannot divide z, so has the form px. Do the
same at qz. [PrimeTouch](A211384Track22PrimeTouch.lean) shows that
a shared prime factor r of u,v forces t into D(p,q,z/r).

Suppose no admissible pair at any smaller product with base > 1
has t in its reduced denominator. [PrimeMany](A211384Track22PrimeMany.lean)
then gives p ≠ q, x,y > 1, gcd(u,v) = 1 and lcm(x,y) = z.
Every power of t dividing D(p,q,z) divides **all three** of

    D(p,r,qz/r),    D(q,s,pz/s),    D(r,s,pqz/(rs))

for every choice of primes r dividing u and s dividing v. The first
two assertions allow composite divisors > 1 as well. If t occurred
earlier, the earlier ratio carrying it is strictly above one by
minimality. Neither alternative yet implies an earlier unit step.

### A sufficient condition from denominators below the first decrease

With n = pqz let R(p,q,z) be the reduced denominator of
a(z)M(n)/(a(pz)a(qz)). This uses only terms below n. By
[DebtPitch](A211384Track22DebtPitch.lean), if Q_p(qz) < Q_p(z)
then a(n)/M(n) < R(p,q,z). This condition is necessary only.
The actual denominator D(p,q,z) equals R divided by its gcd with
a(n)/M(n).

Take a Peak with z ≥ 3 and the shared bound at Y+2. Let b be a
positive common multiple of the following numbers.

* D(p,q,x) for z = rx, r prime outside {p,q}.
* D(p,q,sw) D(r,p,qw) R(r,s,pqw) for z = rsw with distinct
  primes r,s satisfying r ≠ p and s ≠ q.

If p = q the first list alone suffices. Whenever

    (b−1)M(n) ≤ a(n−1),

the original test fails at i = z for **every** positive divisor,
forcing a unit step at z. See [DebtSquare](A211384Track22DebtSquare.lean)
and [DebtFail](A211384Track22DebtFail.lean). The proof allows all
prime repetitions in the earlier denominators. If the test passes,
both sides equal their moduli, so R divides b. Indeed any missing
prime power would survive in an entry on one of these lists, by
[DebtStep](A211384Track22DebtStep.lean) and
[DebtCross](A211384Track22DebtCross.lean). This contradicts the
greedy multiplier being at least b. The size hypothesis on b
and the shared bound are both still needed in this argument.

### Bounds depending on the number of available multiples

At a first decrease put m = a(pqz)/M(pqz) and j = ⌊(G−1)/C⌋.
Here T = jC and 1 ≤ m ≤ j. Assume the shared bound at Y+2
and a passing test at z for d = 1. Then

    4(j+1)³ a(z−1) < m a(z),      (j+1)² a(pz−1) < m a(pz).

The second bound holds for q too. With d = G−jC, use 0 < d ≤ C
to obtain (j+1)³d²C ≤ G³ and (j+1)²dC ≤ G². Use H = mC
in the lower bound from the previous comparison. See
[TopCubic](A211384Track22TopCubic.lean) and
[TopSide](A211384Track22TopSide.lean). Consequently, under the
shared bound, the original test fails at z for every positive
divisor if j M(z) ≤ (4(j+1)³−j)a(z−1) by
[TopBottom](A211384Track22TopBottom.lean).

At a Peak with a passing test and the shared bound, a(z) > 32a(z−1)
and 2Q_p(z) < Q_p(z−1) for each side. For p < q one must have
pz < q(z−1). For odd p and any r dividing z, q < pr implies
prz > qz+pr. See [JointBounds](A211384Track22JointBounds.lean)
and [JointBands](A211384Track22JointBands.lean). For z = rx
with r > 1 and x prime, qx cannot be one above a positive
multiple d of z−1 if p is odd or both r,d are odd. Indeed the
step at qx would more than double, impossible at a semiprime
by [JointSemi](A211384Track22JointSemi.lean).

Independently of the shared bound and test, for bounded z having
odd divisors r < s ≤ 2r, the product at a Peak is bounded.
This includes all multiples of 15 in that range. See
[JointFamily](A211384Track22JointFamily.lean) and
[SuperBridge](A211384Track22SuperBridge.lean). The binary case
uses the low quotients at qz/r and qz/s, which are separated
by at least q but within a factor of two. The unbounded base
case remains open.

### Testing the last term before the product

At a first decrease write A = a(pz−1), B = a(qz−1), Z = a(pqz−1),
K = M(pz)/a(z), D = M(qz)/a(z), X = a(z), Y = a(z−1).
[EdgeLine](A211384Track22EdgeLine.lean) allows G(Z+1) in place of
the old left side. Either left side works, so one may take the larger.

Let t be the proposal at i ≤ z with 1 < i and d dividing a(i).
[EdgeWitness](A211384Track22EdgeWitness.lean) proves the new test
fails and i is a unit step under the four bounds

    4AB ≤ Zt,    2AD ≤ Z,    2KB ≤ Z,    KD(Y+M(z)) ≤ Z.

Indeed if the test passes it passes at u = max(t,X). For the p side
the rounded quotient P satisfies either Pu ≤ 2A or P ≤ K. The q side
has the same alternatives with B,D. Thus PQX ≤ Z in all four cases,
contradicting G(Z+1) ≤ T PQX. See [EdgeCases](A211384Track22EdgeCases.lean)
and [EdgeCap](A211384Track22EdgeCap.lean).

For any integer N with TN strictly below the **original** left side,
suppose the first three bounds hold with N in place of Z. Then the
original test passes at t exactly when both side terms equal their
greedy moduli. If either side exceeds its modulus the last bound with
X in place of Y+M(z) follows from a middle bound. This argument works
for the new test as well, so just the first three bounds with Z
force a unit step at z for a Peak with base a prime power of exponent
at least two and t = Y+2. See [EdgeTriple](A211384Track22EdgeTriple.lean).
The bounds on A,B,K,D remain hypotheses.

### Exact cancellation between the two side moduli

Put n = pqz, m(i) = a(i)/M(i) and write I for the reduced denominator
of a(z)M(n)/(M(pz)M(qz)). For every decrease, even without the shared
bound, [SourceUse](A211384Track22SourceUse.lean) gives

    I divides R(p,q,z),    R(p,q,z) divides m(pz)m(qz)I,
    m(n) < m(pz)m(qz)I.

For p,q prime, I is **exactly** the lcm of the reduced denominators of

    a(z)M(n)/(a(px)a(qy))     for z = rx = sy, r,s prime, r ≠ p, s ≠ q.

[SourceReduce](A211384Track22SourceReduce.lean) first expands both
side moduli by divisibility. Terms from divisors of z cancel.
[SourceDiagonal](A211384Track22SourceDiagonal.lean) computes each
remaining denominator by dividing the following numerator by its gcd
with the indicated factor.

* r = s gives D(p,q,x) with factor Q_r(x) K(r,pqx).
* r ≠ s and z = rsw gives R(ps,qr,w) with factor Q_{rs}(w).

When p = q only the first list is needed. If two squares divide the
same integer then the product of their roots divides it too. See
[SourceSquare](A211384Track22SourceSquare.lean). Under the shared
bound at Y+2, I ≤ m(n) now suffices to force failure of the original
test at z for every positive divisor. The size bound on I is open.

### Explicit bounds at the binary endpoint

Suppose Peak 2 q z, q ≥ 20, z odd with 3 or 5 dividing z,
b ≥ Q₂(z), k ≥ 1 and z < 3·5^(k+1). If t > 1 and

    b a(z) (b³)^k < Q₂(t),

then [JointTailOdd](A211384Track22JointTailOdd.lean) gives q < 4t
under the shared bound and a passing test with i = z, d = 1.
Independently of these two conditions, q ≥ 4t forces
Q₂(qz−1) ≤ Q₂(qz). In fact a(qz) > b M(qz) in that range.
The proof transfers the square bounds along the list of prime
deletions of z/3 or z/5, keeping q in the cofactor.

For fixed b,c and any Peak 2 q z with Q₂(z) ≤ b and qz odd
divisible by 3 or 5, a(qz) ≤ c M(qz) bounds qz in terms of b,c.
See [JointOdd](A211384Track22JointOdd.lean) and
[SuperBridge](A211384Track22SuperBridge.lean). The growth hypothesis
in this last result is supplied by the standalone 4.36.0 proof.

### A polynomial bound at the first nonincrease

Let p ≤ q and z ≥ 3 at the first nonincrease after product 12.
With B = max(2z, 10¹⁰), [OffsetLBound](A211384Track22OffsetLBound.lean)
proves **p < 4 B^600000**. The exponent is deliberately large.

The key input is [OffsetLSurvivor](A211384Track22OffsetLSurvivor.lean).
For any 1 < M ≤ B, set Y = B^100000. There is an integer 1 < t < Y³
that is 1 modulo M with all prime factors greater than Y. Hence t
has at most two prime factors counting multiplicity. Take M = 2z.
The earlier offset argument gives p < 4(t−1)t.

The sieve uses the primes at most Y coprime to M. For a subset S
with product d use F(S) = max(0, log(R/d)) with R = B^99993.
[OffsetLOrth](A211384Track22OffsetLOrth.lean) and
[OffsetLCriterion](A211384Track22OffsetLCriterion.lean) compare the
squared weight on the progression with its independent mean and
subtract the contributions from multiples of the sieving primes.
[OffsetLMertens](A211384Track22OffsetLMertens.lean) bounds the sum
of log(p)/(p−1) through x between log x−1 and log x+10.
[OffsetLEnergy](A211384Track22OffsetLEnergy.lean) bounds the resulting
main term from below. [OffsetLScale](A211384Track22OffsetLScale.lean)
handles the total error including the removal of t = 1.

These additional modules need Lean and Mathlib 4.33.1. After the
core loop with the same output directory and Mathlib on LEAN_PATH,
build the following suffixes in order.

```sh
for suffix in OffsetLCounts OffsetLExpectation OffsetLSize OffsetLDual OffsetLOrth OffsetLRestrict OffsetLCriterion OffsetLMertens OffsetLGain OffsetLPoint OffsetLEnergy OffsetLErrors OffsetLScale OffsetLSurvivor OffsetLBound
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Constant quotients at two coprime terms

Now allow equalities before a Peak. Suppose t = kz+1 is prime,
k > 1, 6kt ≤ p and 4kt² ≤ q. If Q_k(kz) ≥ Q_k(z) then
[RowPrime](A211384Track22RowPrime.lean) gives

    Q_k(kz) = Q_k(t) = Q_k(z),    a(k) divides Q_k(z).

The upper bound on Q_k(t) comes from the offset comparison. A unit
step cannot lose one from Q_k(kz) past Q_k(z), since Q_k(z) ≤ a(kz).
The difference from a(k²z) to a(kt) is exactly Q_k(z).
At k = 2, failure of 3 to divide Q₂(z) therefore forces Q₂(2z) < Q₂(z).

For odd k the lower bound on Q_k(kz) is automatic. Every multiple
of z or t up through D has quotient Q_k(z) if t ≤ D and 4kDt ≤ q,
by [RowScale](A211384Track22RowScale.lean). In particular for j ≥ 0
with 4k(k^j t)t ≤ q, [RowCoprime](A211384Track22RowCoprime.lean) gives

    a(k^(j+1)) divides Q_k(z)^(j+1).

Indeed a(z) and a(t) are coprime, and both are multiplied by the
same factor Q_k(z)^(j+1) under scaling by k^(j+1). This leaves
the case of earlier equalities open.

### At least four distinct prime factors at a large odd endpoint

Fix b,c. For sufficiently large odd y with Prior n, 2y < n,
Q₂(y) ≤ b and a(y) ≤ c M(y), there are four distinct primes
at least 7 dividing y. This allows **arbitrary multiplicities**.
See [FourOddDistinct](A211384Track22FourOddDistinct.lean) and
[SuperBridge](A211384Track22SuperBridge.lean).

In the three-prime case write y = pqrx with p < q < r and all
prime factors of x among these three. The earlier argument bounded
p. The bounds in [FourOddMiddleGap](A211384Track22FourOddMiddleGap.lean)
and [FourOddWide](A211384Track22FourOddWide.lean) control the
remaining primes and the powers in x. In particular a large r can
occur at most twice. [FourOddAllThree](A211384Track22FourOddAllThree.lean)
separates these two cases and excludes both. If y has exactly four
prime factors counted with multiplicity, the only possibility for
large y is therefore squarefree with bounded smallest prime.

### A uniform exponent for a binary peak

In the binary case above let q ≥ 20, 1 < d, 8d ≤ q and
Q₂(z)^11 < Q₂(d). If z is odd and divisible by 3 or 5,
either of the following implies there is a prime r dividing z
with q < 10r.

* The shared bound holds at Y+2 and the original test passes at
  i = z with divisor 1.
* Q₂(qz) < Q₂(qz−1).

See [JointTailReset](A211384Track22JointTailReset.lean).
Both conditions imply a(qz) ≤ Q₂(z) M(qz). The proof compares
the quotients after deleting primes from z, with the exponent
independent of their number. This still requires the witness d.

### A failed rounding test for polynomially large primes under the shared bound

At a Peak with 26 ≤ z composite, p ≤ q and B = max(6z,10¹⁰),
assume the shared bound at Y+2 and p ≥ 12 B^600000.
[ShareSieve](A211384Track22ShareSieve.lean) proves that the test fails
at i = z for **every positive d**. This gives a smaller counterexample
in the original OMA notation by
[ShareEarlier](A211384Track22ShareEarlier.lean). Earlier equalities
are allowed throughout. The shared bound and the size restriction
remain hypotheses.

Choose the rough t above with M = 6z. Put A = Q₃(z).
[OffsetLRough](A211384Track22OffsetLRough.lean) proves

    A(a(t)−a(t−1)) ≤ a(t−1).

The offset comparison gives (G−H)A < G by
[SharePrice](A211384Track22SharePrice.lean). With the shared
bound this gives A K(p,z) ≤ Q_p(z−1), and similarly for q.
If both side terms equal their moduli, the comparison at z−1
forces A² a(z−1) < a(z).

On the other hand, equality Q₂(3z) = Q₂(z) follows from
[OffsetLTogether](A211384Track22OffsetLTogether.lean).
The product comparison at 2,3,z−1 now gives

    a(z)² ≤ a(6z) a(z−1) ≤ A² a(z) a(z−1).

This excludes simultaneous equality with the moduli.
[ShareCross](A211384Track22ShareCross.lean) concludes by the
single-side failure criterion. In particular, the proof does
not need a bound on the number of prime factors of z.

### Order of products when earlier equalities are allowed

For z ≥ 24 and B as above, take p ≥ 4 B^600000,
q ≥ 4 B^600000 w. Then Q₂(uz) = Q₂(z) and Q₃(uz) = Q₃(z)
for every positive odd u ≤ w. If w ≥ 576 b⁵ then
[OffsetLPolyOrder](A211384Track22OffsetLPolyOrder.lean) gives

    a(xz) a(yz) < a(c) a(d)    whenever xz·yz < cd,

for positive x,y, with c,d > 1, all four indices at most b
and d odd or of the form uz or 2uz for odd u. Rescale both
lower indices by 3^j and d by 3^(2j) to make room for rounding
the lower indices up to odd multiples of c.

When b = z², r a(z−1) ≤ a(z) implies Q₂(z) > r^⌊(z−5)/2⌋
and Q₃(z) > r^(2⌊(z−7)/3⌋). See
[OffsetLPeakExp](A211384Track22OffsetLPeakExp.lean).
These comparisons are independent of the shared bound.

For the additional Mathlib modules below, first build Bridge
and the OffsetL sieve modules above. Then build in this order.

```sh
for suffix in OffsetLDouble OffsetLPolyOrder OffsetLPeakExp ShareSieve ShareEarlier
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### All primes at an odd binary endpoint with factor 3 or 5

For a Peak with p = 2 and qz odd divisible by 3 or 5, let d > 1
with Q₂(d) > Q₂(z)^23. Under the shared bound and a passing test
at z for divisor 1, **every prime factor of qz is below 400d**.
The same conclusion follows from Q₂(qz) < Q₂(qz−1) alone.
[JointTailAll](A211384Track22JointTailAll.lean) allows arbitrary
prime gaps and repeated largest factors.

### A polynomial upper bound for the smaller prime at every first decrease

Put B = max(6z,10¹⁰). At **any** Peak with p ≤ q,

    p < B^2100006.

[OffsetLUniversal](A211384Track22OffsetLUniversal.lean) allows
equalities at earlier products and makes no assumption on the
rounding test or shared bound. It also proves Q_p(z) < Q_p(qz)
for any 1 < z and B^2100006 ≤ p ≤ q under Prior(pqz).
The last assertion allows composite multipliers.

For z ≥ 24 suppose p ≥ 4 B^600000 and q ≥ 7200000 z⁵ B^2100000.
Let b = 5 B^300000 z, A = Q₃(z) and use the rough t = kz+1
from the sieve with M = 6z. For i ≥ 2t and (i+2)z ≤ b,
the product comparison at (i+2)z, t−1, iz, t gives

    A(a((i+2)z)−a(iz)) < a(iz).

For odd i the two endpoint tripling quotients equal A, so
integrality gives the same quotient at every intervening index.
See [OffsetLTail](A211384Track22OffsetLTail.lean). The same argument
works for doubling. The interval includes both neighbors of a
prime r between 2 B^300000 z and 4 B^300000 z by Bertrand's postulate.

The tripling equality at those neighbors lets us compare the
indices r−1,r+1 against r,r. Since (r−1)(r+1) < r² we get

    a(r−1) a(r+1) < a(r)².

But a(r) = a(r−1)+1 and both neighbors are divisible by 3, forcing
the strict reverse inequality by [OffsetLAtPrime](A211384Track22OffsetLAtPrime.lean).
For z < 24, [OffsetLShort](A211384Track22OffsetLShort.lean) gives
p < 564 or q < 10904 by comparison with Q₂(29).

After the preceding Mathlib modules build these additional files.

```sh
for suffix in OffsetLPolyPrice OffsetLWide OffsetLClash OffsetLBertrand OffsetLPeakBound OffsetLUniversal
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

The proof leaves decreases with a smaller p open. In particular
the new bound does not imply a failed test there.

### Explicit bounds for each fixed base

Write F(0) = 2 and F(r) = 576 (4(r²+1) F(r−1)+1+F(r−1))⁵
for r > 0. If Prior n holds and F(r) < n, some d between 2 and
F(r) has Q₃(d) > r. A bounded maximum would propagate along
multiples of a maximizing index, forcing a contradiction at the
two neighbors of a prime by [OffsetLCeilEscape](A211384Track22OffsetLCeilEscape.lean).

At a Peak with p ≤ q and p ≥ 3 this gives

    qz < 8 F(Q₃₁(z)²).

See [OffsetLCeilBox](A211384Track22OffsetLCeilBox.lean).
If p = 2 and q ≥ 800 F(Q₂(z)^46), every two odd divisors r < s
of z satisfy 2r < s. When z is odd divisible by 3 or 5, the
shared bound then forces a failed test at z with every positive d.
For composite z ≥ 26 this gives a smaller counterexample in OMA
notation. [FiniteChoice](A211384Track22FiniteChoice.lean) combines
these alternatives for an arbitrary decrease. These bounds grow
too rapidly for straightforward enumeration.

[FiniteGrowth](A211384Track22FiniteGrowth.lean) gives growth
above doubling inside any ordered prefix. If u > 2v > 0,
ux ≤ vy, x ≥ 8v F(b²) and y ≤ n then b a(x) < a(y).
Hence either AboveTwo holds or there is an upper bound for all
n with Prior n. This yields the odd factor count and four-prime
restrictions unconditionally in Lean 4.33.1 via
[FiniteSupport](A211384Track22FiniteSupport.lean).

After Bridge and the previous Mathlib modules, build the following files.

```sh
for suffix in OffsetLCeilEscape OffsetLCeilDyadic OffsetLCeilBox FiniteGrowth FiniteEndpoint FiniteChoice FiniteSupport
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Five large prime factors counting multiplicity

Fix b. There is a t depending only on b such that **at most five**
primes ≥ t, counting repetitions, divide either of the following.

* An odd x with Prior n, 1 < x, 2x < n and Q₂(x) ≤ b.
* The product qz at a Peak with p = 2, z odd and Q₂(z) ≤ b.

At equality their product Y is 1 modulo 15. The results
[FiniteFive](A211384Track22FiniteFive.lean) allow equality in earlier
comparisons. The threshold depends on b, so this does not yet give a
uniform bound across all first decreases.

Any nonempty product d of at most four of these prime factors
inherits Q₂(d) ≤ b. For 2d < n in the first case, a(d) > b M(d)
by [ListBack](A211384Track22ListBack.lean). Otherwise d has four
distinct prime factors by the result above, forcing exactly four
and hence a bounded least prime. Thus Q₂(d−1) ≤ Q₂(d), excluding
d ≡ 1 modulo 15 by the comparison at (d−1)/3 and (d−1)/5.
At a binary Peak the same proof works for every proper divisor of qz.
When at least five large primes occur, all needed subproducts are proper.

[ResidueTree](A211384Track22ResidueTree.lean) checks the sorted lists
in the units modulo 15. It rejects a branch whenever a subproduct
of length at most four is 1. No list of length six survives, and
the eight possible lists of length five all have product 1.
[ListCap](A211384Track22ListCap.lean) transfers this calculation
to the actual divisors. [MaximalProduct](A211384Track22MaximalProduct.lean)
also gives a(Y) ≤ b M(Y) with at least four distinct factors
in the odd prefix case.

After FiniteGrowth and the core modules, build FiniteFive.

```sh
f=A211384Track22FiniteFive
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Descent when all prime factors of qz are large

For each b there exists t such that at a Peak with p = 2, z odd,
Q₂(z) ≤ b and all prime factors of qz at least t, the shared bound
at Y+2 forces the original test to fail at z for every positive d.
For composite z this gives a smaller counterexample by
[FiniteFiveOnly](A211384Track22FiniteFiveOnly.lean). There is no
restriction on the ratios of the primes in this statement.

If the test passes then a(z) = M(z). Under the same quotient
bound, [FiveOnly](A211384Track22FiveOnly.lean) proves that every
odd index with all prime factors sufficiently large and with a
bounded greedy multiplier has **exactly five distinct primes**,
each occurring once. This would put six large prime factors in
qz, counting repetitions, which the previous result excludes.

For four distinct primes p < q < r < s write the index as pqrsx.
The five-factor bound gives x = 1 or x a prime in the same set.
The three deletion terms for the p quotient now have bases
rsx, qsx and qrx. [FourListCenters](A211384Track22FourListCenters.lean)
scales the four indices by x. In the close case, either pqrx or
prsx is 1 modulo 3, since 3 does not divide x. Both products have
at most four factors, so the predecessor bound applies to the
required one. [FourListLeast](A211384Track22FourListLeast.lean)
then bounds p by the same logarithmic comparison as before.

The shared bound is still required, and the threshold is not
uniform in b. After FiniteFive and FiniteChoice, build the new
Mathlib module as follows.

```sh
f=A211384Track22FiniteFiveOnly
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### The power of two in any low index is bounded

Fix b. Under Prior n, if 0 < x, 2x < n and Q₂(x) ≤ b, then
**the exponent of 2 in x is bounded in terms of b alone**.
The same bound, after adjustment, applies to k when x = 2^k−1.
See [OffsetLMersenneFinite](A211384Track22OffsetLMersenneFinite.lean).
For a binary Peak with z odd and Q₂(z) ≤ b this bounds the
exponent of 2 in q−1, and also in qz−1 if b M(qz) < a(qz).

Delete all odd prime factors of x to get a low doubling quotient
at 2^k. If k is large the prime power predecessor rule gives a
low quotient at 2^k−1. The odd factor count bounds the length of
any strictly increasing divisibility chain in this number. Thus a
large k has a large prime divisor r. Now 2^r−1 divides 2^k−1.

* Put X = 2^((r−1)/2). If 2^r−2 were low, then both 2(X−1)
  and 2(X+1) would be low by odd deletion, contradicting spacing.
  Thus 2^r−1 has bounded greedy multiplier, and the short product
  test and the five-factor bound force exactly five large prime
  factors and residue 1 modulo 15.
* Every such factor is 1 modulo r by
  [OffsetLMersenneOrder](A211384Track22OffsetLMersenneOrder.lean).
  For d = 3 or 5, take a proper nonempty subproduct equal to 1
  modulo d, by comparing prefix products. Its complement also
  has this property. One is 3 modulo 4 since their product is.
  The predecessor of this choice is low and divisible by 2dr
  with odd quotient. Therefore 6r and 10r are both low, again
  contradicting spacing by
  [OffsetLMersenneClash](A211384Track22OffsetLMersenneClash.lean).

### Separation in the remaining five-prime case

For y = pqrsu as above, every successive prime exceeds twice the
previous one and at most one ratio is at most six. Such a pair
must both be 2 modulo 3, with the other three 1 modulo 3.
[FiveGaps](A211384Track22FiveGaps.lean) uses the predecessor test
on all proper divisors. If x < z ≤ 6x are two factors and h is a
product of complementary prime factors, then 3 cannot divide hz−1
as (hz−1)/3 would be too close to hx. This applies also when one
of x,z is itself a product of two primes and two other prime
factors remain available, by [FiveMixed](A211384Track22FiveMixed.lean).

After FiniteGrowth and the core modules, build the new Mathlib file.

```sh
f=A211384Track22OffsetLMersenneFinite
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### A smaller prime with bounded doubling quotient

For every b and T there exists a threshold such that, under Prior n,
any prime q above that threshold with 2q < n and Q₂(q) ≤ b admits
a prime r with T ≤ r < q/2 and Q₂(r) ≤ b.
[FiniteSmooth](A211384Track22FiniteSmooth.lean) includes the corresponding
result for q in an odd-base binary peak. This descends in size on
low quotients alone. It does not show a quotient decrease at r.

* For a fixed t, the part of any low index supported on primes
  smaller than t is bounded uniformly, including for even indices.
  At fixed i > 0 and odd p, a low quotient at 2^i p^k gives low
  quotients at 2^i p^j−1 for sufficiently large j ≤ k. Periodicity
  gives arbitrarily long strict divisibility chains among these
  odd predecessors if k is unbounded, violating the factor count.
  See [OffsetLPeriodicChain](A211384Track22OffsetLPeriodicChain.lean).
* The low quotient at q−1 therefore gives a large odd prime p
  with 2^i p dividing q−1, where i is the exponent of 2 in q−1.
  Project to 2^i p, then to its low predecessor, then to a large
  prime r dividing that predecessor. If neither division is proper,
  r and q are twins around 2^i p. This forces 3 to divide 2^i p
  even though p > 3. See [PrimeScale](A211384Track22PrimeScale.lean).

### Simultaneous spacing for five distinct prime factors

Let y = pqrsu with the primes increasing and write A through E for
the quotients by the respective primes. Under FiveRules,
[FiveLayoutProof](A211384Track22FiveLayoutProof.lean) gives nine
pairwise separated low indices A through E and B/p through E/p.
If p is 1 modulo 3 add (A−1)/3. If p is 2 modulo 3, for each of
B through E choose X or X/p congruent to 1 modulo 3 and add its
predecessor divided by 3. The larger of any two selected indices
is at least twice the smaller. Their underlying divisors share
a large prime, excluding accidental near coincidences after division.

After OffsetLMersenneFinite, build the new Mathlib module with

```sh
f=A211384Track22FiniteSmooth
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Products of four odd primes divisible by seven

Fix b and c. In an ordered prefix, every sufficiently large y
that is a product of four odd primes, with 7 dividing y, 2y < n
and Q₂(y) ≤ b, satisfies a(y) > c M(y).
[FiniteSeven](A211384Track22FiniteSeven.lean) allows any order
and multiplicity of the primes.

Earlier results reduce the failure case to 7 < q < r < s with
y = 7qrs. Write X, Y, Z, U for the quotients Q₇ at qr, qs, rs, qrs.
The deletion bound gives U ≤ cXYZ. Interval comparisons give
Z² ≤ b⁴U when q ≥ 14. A second comparison in the separated case
places XZ and Z on successive intervals and gives XZ² ≤ b⁹U.
See [FourBoundSquare](A211384Track22FourBoundSquare.lean) and
[FourBoundTriple](A211384Track22FourBoundTriple.lean).
[FourBoundSeven](A211384Track22FourBoundSeven.lean) bounds q,
then the square comparison bounds r and s in succession.

### Large prime exponents at even indices

The same Mathlib module also proves that unbounded prime exponents
at low indices would require x ≡ 2 modulo 4 and arbitrarily large
primes p with a low index 2p^j−1 made of exactly five large prime
factors. The exponent j can be bounded in terms of b and the
threshold for these factors. The divisibility construction is in
[OffsetLPeriodicFive](A211384Track22OffsetLPeriodicFive.lean).

After FiniteSmooth and the core modules, run

```sh
f=A211384Track22FiniteSeven
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Descent from a large even index to a prime deletion or its neighbor

Fix b, c and a lower cutoff t. Let Prior n hold, 4x < n,
Q₂(2x) ≤ b and a(2x) ≤ b M(2x). For sufficiently large x,
[FiniteEven](A211384Track22FiniteEven.lean) gives an odd prime
r dividing x with d = x/r ≥ t and at least one of

* a(2d) ≤ b M(2d) and Q₂(2d) ≤ b,
* a(2d−1) = M(2d−1), Q₂(2d−1) ≤ b and a(2d−1) > c a(2d−2).

Here r may be any odd prime, with no restriction on the other
factors. The even alternative inherits its quotient bound by
[OffsetLEvenSpread](A211384Track22OffsetLEvenSpread.lean).
This conclusion concerns jumps, so a further argument is needed
to produce a smaller composite unit step.

The key is that some deletion d has arbitrarily large two-step
rise a(2d)/a(2d−2), for sufficiently large x. If all such rises
are small, compare Q₂(d)² to Q₂(e) at another deletion e > d or
at x. Spacing forces a ratio of at least six away from the
exceptional ratio near three. Three distinct deletions provide
the common factor that excludes this exception. The case of
two deletions uses [OffsetLEvenPair](A211384Track22OffsetLEvenPair.lean).
The resulting product bound contradicts growth via
[OffsetLEvenSize](A211384Track22OffsetLEvenSize.lean).
If 5 divides x, [EvenFiveClash](A211384Track22EvenFiveClash.lean)
uses spacing at 2y and ⌊10y/3⌋ whenever 5y is a large deletion.

The four-prime restriction at 7 also holds at 11. One of rs, 11rs
is 1 modulo 3, so the low quotient at its predecessor gives a new
low quotient after division by 3. This forces 22q ≤ r when q is
large by [FourBoundElevenSpace](A211384Track22FourBoundElevenSpace.lean).

After FiniteSeven and the core modules, run

```sh
f=A211384Track22FiniteEven
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Eliminating all five large primes

[FiniteLayout](A211384Track22FiniteLayout.lean) gives the following
consequences in Lean 4.33.1, allowing equality in prior comparisons.

* Fix b and c. For a sufficiently large threshold t, every odd
  y > 1 with 2y < n, Prior n, Q₂(y) ≤ b and all prime factors
  at least t satisfies **a(y) > c M(y)**.
* Fix b. Every low odd index contains at most **four** sufficiently
  large prime factors, counting repetitions. The previous five-factor
  equality would give a product Y of five such factors with
  a(Y) ≤ b M(Y) and Q₂(Y) ≤ b, which the first result excludes.
* The exponent of **every** prime in **every** positive low index
  is bounded solely in terms of b. The shifted product with five
  large factors from FiniteSeven is now impossible.
* At a Peak with p = 2 and z odd, Q₂(z) ≤ b, it suffices that every
  prime factor of **z** exceeds the threshold for b. Under the
  shared bound at Y+2, the test fails at z for every positive divisor,
  giving Earlier (2qz) for composite z. There is no lower bound on q
  beyond primality. The shared bound and dependence on b remain.

Here is the final comparison for y = pqrsu with all factors large.
Use A through E as in the simultaneous spacing result and write H
for the maximum of Q₂(d) over 2 ≤ d ≤ A. Increase b to include c.
Let F be the product of the four Q_p quotients at B/p through E/p.
Then Q_p(A) ≤ bF by [LayoutUpper](A211384Track22LayoutUpper.lean).
Choose k ≥ 100000 with

    2^(10000k+100) ≤ p < 2^(10000(k+1)+100).

[JointFiveBound](A211384Track22JointFiveBound.lean) handles all 14
orders of the four starting and ending indices. Each uses the
available low intervals above the respective indices to bound F by

    R (b^12 H)^(9995k),

where R is a product of at most 32 quotients with multiplier
2^11000+1 at indices in [2,A]. The same R can be inserted into the
lower bound R H^(9996k) ≤ Q_p(A) by
[LayoutInsert](A211384Track22LayoutInsert.lean) and
[LayoutRoom](A211384Track22LayoutRoom.lean). Cancelling yields
H ≤ b^120000, impossible for large A by tripling growth.
[LayoutComplete](A211384Track22LayoutComplete.lean) supplies the cost
estimate to the general comparison.

After FiniteEven, FiniteFiveOnly and the core modules, run

```sh
f=A211384Track22FiniteLayout
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Reduction to odd resets with both bounded and large factors

[OffsetLOddFinite](A211384Track22OffsetLOddFinite.lean) proves the
following equivalence for the OMA recurrence.

* For each b, indices x with Prior n, 2x < n and Q₂(x) ≤ b are bounded.
* For each b, the ratios a(y)/a(y−1) on sufficiently large odd exact
  resets a(y) = M(y) with Prior n, 2y < n and Q₂(y) ≤ b are bounded.

In particular the bound on the jump can depend arbitrarily on b.
The proof of the reverse implication uses the six successive prices
in [OffsetLOddVariable](A211384Track22OffsetLOddVariable.lean).
Four consecutive low indices are impossible far out. Walking to the
left therefore gives a large jump, which is an exact reset. If every
such reset is even, repeated descent through odd prime divisors
provides a long chain. Products of consecutive prime divisors give
a large divisor congruent to 1 modulo a prescribed integer after
discarding a bounded smooth part. Near a bounded power of two times
that divisor, all four offsets exclude the required even resets.
[OffsetLEvenStop](A211384Track22OffsetLEvenStop.lean) completes this
argument. A uniform jump bound would bound all first decreases with
bounded base, in either order.

[FiniteMixed](A211384Track22FiniteMixed.lean) gives additional
information at an individual binary Peak with Q₂(z) ≤ b. Fix c ≥ 2.
There is a cutoff v depending only on c and b. For every t, when qz
is sufficiently large, there is an odd y < qz with

* a(y) = M(y), a(y) > c a(y−1), Q₂(y) ≤ c⁶b and gcd(y,30) = 1,
* a prime divisor in [7,v) and a prime divisor at least t,
* at least four distinct prime factors and at most four prime
  factors at least v counted with multiplicity,
* three distinct prime deletions with remaining index at least t.

The cutoff v is independent of t. This does not yet exclude all
such y or show that a rounding test fails.

After FiniteLayout and the core modules, run

```sh
for suffix in OffsetLEvenFinite FiniteMixed OffsetLOddFinite
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean"
done
```

### Binary descent at all large odd multiples of eleven

Fix b. At any Peak with p = 2, z odd and sufficiently large,
11 dividing z and Q₂(z) ≤ b, the shared bound at a(z−1)+2 forces
the rounding test to fail at z for every positive divisor. Thus
z is a smaller composite unit step. There is no restriction on q
or on the remaining prime factors or their multiplicities. See
[FiniteEleven](A211384Track22FiniteEleven.lean). The dependence on
b and the shared bound remain.

The stronger intermediate statement holds for each fixed c.
Every sufficiently large low odd multiple y of 11 with 2y < n
and Prior n satisfies a(y) > c M(y).

* Suppose otherwise. There are four distinct prime factors. Each
  prime other than 11 is at least 22 by applying isolation after
  multiplication by a large common factor.
* Given two such primes q < r, choose a third s distinct from
  11,q,r with qs sufficiently large. If r < 22q, comparing rs
  to 11qs and qs gives 2q < r < 11q/2. One of rs−1 and 11rs−1
  is divisible by 3. Its third has a low quotient and is too
  close to qs or 11qs. [MixedSpace](A211384Track22MixedSpace.lean)
  works even if s is smaller than q and r.
* Thus the indices obtained by deleting primes other than 11
  are separated by a factor of at least 22. Apply the square
  inequality and telescope the ordered deletions using
  [MixedGap](A211384Track22MixedGap.lean). This argument works
  for any number of deletions.

The same Mathlib file proves a(y) > c M(y) when y is a product
of four odd primes divisible by **13**, by
[FourBoundThirteenResult](A211384Track22FourBoundThirteenResult.lean).
There is also a general size bound for fixed p ≥ 5 prime when the
other distinct primes are all at least 1000p² and successive
ratios are at least 1000p², in
[MixedStretch](A211384Track22MixedStretch.lean).

After FiniteMixed and the core modules, run

```sh
f=A211384Track22FiniteEleven
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Binary descent on up to four distinct prime factors

Fix b. For sufficiently large odd z with at most four distinct
prime factors, if 7, 11 or 13 divides z, any Peak with p = 2 and
Q₂(z) ≤ b satisfying the shared bound gives a failed rounding
test at z for every positive divisor. Thus z is a smaller composite
unit step. [FiniteFew](A211384Track22FiniteFew.lean) allows arbitrary
exponents. There is no restriction on the second prime q.
The limitation to four distinct primes is unnecessary at 11.

The new cases are y = pqrsm with p = 7 or 13 and p < q < r < s,
where m is supported on those four primes. Write X,Y,Z for Q_p
at qrm, qsm, rsm. The spacing and square arguments at these three
indices bound r. For s ≥ 10000qr write w = sm. The simultaneous
low quotients at w, pw, qw and rw give

    X Y Q₂(i) ≤ b⁶ Z      at p = 7,
    X Y Q₂(i) ≤ b⁷ Z      at p = 13

for 1 < i ≤ w/10000 and large w. Here b is enlarged to include
the assumed upper bound on a(y)/M(y). The deletion estimate and
the square estimate give a reverse comparison Z ≤ b⁶ X Y.
This bounds all doubling quotients on a growing interval, which
contradicts tripling growth. See
[FourBoundSevenSmallCost](A211384Track22FourBoundSevenSmallCost.lean)
and [FourBoundScaledCost](A211384Track22FourBoundScaledCost.lean).

[MixedNear](A211384Track22MixedNear.lean) also bounds Q₇(x)Q₇(y)
by b⁷Q₇(z) at three low indices x,y,z with x ≥ 1000, 14x ≤ y,
2y+3 ≤ z ≤ 7y/2, 14z < n and Q₂(7z) ≤ b.

After FiniteEleven and the core modules, run

```sh
f=A211384Track22FiniteFew
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### An earlier low quotient without maximizing the decrease

Fix k and b. For 1 < z ≤ k supported on at most two distinct
primes, and q a sufficiently large prime, assume Prior(2qz) and
Q₂(qz) ≤ b. Then **Q₂(qz−1) ≤ Q₂(qz)**. No maximization among
the pairs at 2qz is required. For a first comparison
Q_p(qz) ≤ Q_p(z) with p ≤ q and q sufficiently large, p must
equal 2 and there is also an earlier odd exact reset.
[OffsetLEndFinite](A211384Track22OffsetLEndFinite.lean) combines
this with the variable jump criterion.

Suppose a(qz) ≤ b M(qz). In the two-prime case write qz = psx
with p < s dividing z. [OffsetLEndCost](A211384Track22OffsetLEndCost.lean)
gives a(2psx) a(x) ≤ C a(px) a(sx) for a fixed C. Two product
comparisons then bound a(y)/a(d) by C² at indices separated by a
factor strictly greater than two, contradicting growth. The
special binary cases include a separate estimate at s = 5.
This gives a low quotient at an earlier index, which need not
itself be a quotient decrease.

### Three deletions with a close pair

For Q₇ at x,y,z,t write X,Y,Z,T respectively. Under Prior n,
1000 ≤ x, 14x ≤ y, 2y+10 ≤ z, 2z ≤ 7y, 14z+100 ≤ t and
14t < n, assume Q₂ ≤ b at x,y,z,7z,t,7t.
[MixedFull](A211384Track22MixedFull.lean) proves

    X² Y Z ≤ b¹⁴ T.

Overlap two copies from x at 7z using the floor and ceiling of
7z/13. This yields a triple quotient. Compress across t, doing
the same for the transfer from y. The final three intervals start
at 3⌈t/3⌉, 5⌈61t/100⌉ and 11⌈56t/100⌉ and end before 14t.
[FourBoundMixedTransfer](A211384Track22FourBoundMixedTransfer.lean)
gives an analogous estimate for 13 with 26x ≤ y, 2y+10 ≤ z,
2z+10 ≤ 13y, 200z ≤ t, 26t < n and low quotients at x,y,z,13y,
13z,t,13t, using b¹⁶.

After OffsetLOddFinite and the core modules, run

```sh
f=A211384Track22OffsetLEndFinite
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Arbitrary prime factors at seven

For fixed b and c, every sufficiently large odd multiple y of
**3, 5, 7 or 11** with Prior n, 2y < n and Q₂(y) ≤ b satisfies
a(y) > c M(y). There is no restriction on the other factors or
their multiplicity. Thus at a binary Peak with sufficiently large
odd z divisible by any of these four primes, Q₂(z) ≤ b and the
shared bound at a(z−1)+2 imply that the rounding test fails at z
for every positive divisor and z is a smaller composite unit step.
See [FiniteSmall](A211384Track22FiniteSmall.lean).

Here is the new case at seven. Write y = 7x. The case with at
most four distinct prime factors has already been settled. List
the indices d = x/r for distinct prime factors r other than 7 in
increasing order. Their number is bounded in terms of b.
By [MixedDistance](A211384Track22MixedDistance.lean), for any two
entries d < e either 14d+100 ≤ e or 2d+10 ≤ e ≤ 7d/2.
There is at most one close pair. Two consecutive close pairs
violate the same comparison between the first and third entries.
For disjoint pairs the cross products would differ by a factor
less than two. See [MixedCross](A211384Track22MixedCross.lean).

The ordinary steps use the square estimate. At a close pair
following a wide step, use the four-term estimate in MixedFull
to telescope three steps at once. [MixedChain](A211384Track22MixedChain.lean)
then bounds the first quotient. If the first two entries are close
instead, applying the same argument to the tail bounds the ratio
of the second quotient to the first. Either case bounds the first
index d. Absorb Q₇(d) into the constant and repeat on the tail.
Two bounded entries bound x by their product.

### A general square estimate for odd primes above thirteen

For p ≥ 17 prime, x ≥ 10000, 2px+100 ≤ t and 2pt < n, if Prior n
and Q₂ ≤ b at x, px, t and pt then

    Q_p(x)² ≤ b^(4k+9) Q_p(t)

for a choice of k depending only on p satisfying
17·4^k ≤ p ≤ 70·5^k. The proof splits the rise into factors
of five and a final multiplier of 3, 5 or 7. In particular the
spacing threshold in MixedStretch can be reduced from 1000p² to
2p+1 for these p by applying OddSquare.size to
[mixed_large_square](A211384Track22OffsetLFiveSquare.lean).

After FiniteFew and the core modules, run

```sh
f=A211384Track22FiniteSmall
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### A bounded interval for the middle primes

Fix b and c. Suppose an odd index z = pqrsx with exactly the
distinct prime divisors p < q < r < s satisfies Prior n, 2z < n,
Q₂(z) ≤ b and a(z) ≤ c M(z). There is a constant k depending
only on b and c. For every L, if x ≤ L and z is sufficiently
large in terms of b, c, L, then

    17 ≤ p ≤ k,    L ≤ q,    2p < q,    2q < r < pq/2,    2r < s.

In particular for squarefree z the three larger primes grow
unboundedly with z and the middle two have bounded ratio.
[MixedRatio](A211384Track22MixedRatio.lean) uses the square
estimate for Q_p twice if r is large compared with pq.
[MixedNarrow](A211384Track22MixedNarrow.lean) then separates
rs and pqs. [MixedLargest](A211384Track22MixedLargest.lean)
rules out bounded r and x with arbitrarily large s.

At a binary Peak under the shared bound at a(z−1)+2, outside
this interval for c = 1, the rounding inequality fails at z
for every positive divisor. In particular z itself is a smaller
composite unit step. See [FiniteWindow](A211384Track22FiniteWindow.lean).
The theorem leaves the interval and unbounded residual factors open.

After FiniteSmall and the core modules, run

```sh
f=A211384Track22FiniteWindow
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### One odd residue class with no increase in the quotient bound

Fix b and any lower cutoff t. Whenever x is sufficiently large,
Prior n holds, 2x < n and Q₂(x) ≤ b, there is a y with

    t ≤ y ≤ x,    y ≡ 1 mod 6,    Q₂(y) ≤ b < Q₂(y−1),    a(y) ≤ b M(y).

In particular a bound for these y bounds every low index at the
**same b**. The proof in [JointManyTotal](A211384Track22JointManyTotal.lean)
uses even indices prime to three. If there is no such y, each
large even index of this kind with a bounded greedy multiplier
yields another by deleting an odd prime. Otherwise there would
be an odd jump with residue 0 or 1 modulo 3. A long chain of
these deletions forces a divisor d congruent to 1 modulo an
arbitrarily prescribed integer. Two backward steps at the
corresponding multiple of d, an odd deletion and two more steps
would violate the uniform bound on powers of two. See
[JointManyMod](A211384Track22JointManyMod.lean). This rules out
large low even indices that are 1 modulo 3. Applying this to
the predecessors of large primes and semiprimes restricts all
prime factors of a large low odd index, enabling the final
application of the even deletion argument.

At a binary Peak with Q₂(z) ≤ b and sufficiently large qz,
[FiniteFloor](A211384Track22FiniteFloor.lean) gives an odd composite
y < qz of this kind and a cutoff u ≥ t+2, bounded in terms of b,t.
Write c = Q₂(y). Every divisor of y at least u has quotient c,
and c is a lower bound from u onward when 2x < 2qz.
There are at least four distinct prime factors and none below 13.
For some prime factor p > u+b+t,

    Q₂(p) = Q₂(p−1) = c,    a(2p) − a(2p−2) = c,    3 divides c.

These equalities and the strict drop from y−1 to y do not imply
failure of the original rounding inequality.

### Large repeated primes

If p² divides any low odd index and p is sufficiently large in
terms of b and C, then a(2p+2) = M(2p+2) > C a(2p+1). Both
2p+2 and 6p+6 are low, and every odd prime factor of p+1 is
at least 37. Indeed p ≡ 127 modulo 192 by SixtyFour. A low
quotient at 2p+1 would give one at (2p+1)/3 too close to p.
[MixedRepeatFactors](A211384Track22MixedRepeatFactors.lean)
compares the odd deletions of 6p+6 with p and (p−1)/3.

After FiniteWindow and the core modules, run

```sh
f=A211384Track22FiniteFloor
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Removing thirteen in the residue class of the earlier minimum

For fixed b,c and sufficiently large y, assume OddBand n b y,
13 divides y and y ≡ 1 modulo 3. Then **a(y) > c M(y)**,
with arbitrary prime multiplicities and no restriction on the
number of prime divisors. In particular all prime factors of y
in the earlier minimum result can be required to be at least 17.
At a binary Peak with this base, the shared bound at a(y−1)+2
forces failure of the rounding test for every positive divisor,
and y is an earlier composite unit step. The quotient bound and
the shared bound are still needed for this last implication.
See [FiniteThirteen](A211384Track22FiniteThirteen.lean).

Write y = 13x and order the indices d = x/r obtained by deleting
a prime r other than 13. The new comparison for four successive
indices d < u < v < t with 26u+100 > v is

    Q₁₃(d)² Q₁₃(u) Q₁₃(v) ≤ b¹⁷ Q₁₃(t).

The last index may be x. The interval argument in
[FourBoundMixedNear](A211384Track22FourBoundMixedNear.lean)
uses 6u ≤ v or 78v ≤ t. Predecessors after multiplication by
a common factor force this alternative and isolate the close
pairs. In [FourBoundMixedColor](A211384Track22FourBoundMixedColor.lean)
the case with just one large prime uses y ≡ 1 modulo 3.
Combining the four-index comparison and the ordinary square
steps bounds the first deletion. Absorbing that factor and
repeating bounds x by [FourBoundMixedTotal](A211384Track22FourBoundMixedTotal.lean).
For arbitrary residues, thirteen_short still bounds one deletion.

After FiniteFloor and the core modules, run

```sh
f=A211384Track22FiniteThirteen
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Multiples of seventeen on up to four prime factors

Fix b,c. Every sufficiently large odd y divisible by 17 with
at most four distinct prime factors, Prior n, 2y < n and
Q₂(y) ≤ b satisfies a(y) > c M(y), without any restriction on
the exponents or on the residue modulo 3. For a binary Peak with
such a base, the shared bound at a(y−1)+2 therefore forces earlier
descent through the failed rounding inequality at y.
See [FiniteSeventeen](A211384Track22FiniteSeventeen.lean).

In the four-prime case write y = 17qrsm with 17 < q < r < s.
The predecessor tests at rs and 17rs force 6q < r for large s.
With x = qrm, u = qsm, v = rsm and t = qrsm, when r is large
the placement of three doubling intervals and one tripling
interval in [OffsetLSeventeenPack](A211384Track22OffsetLSeventeenPack.lean)
gives Q₂(i) ≤ (b+c)¹⁵ for 1 < i ≤ v/1000. This bounds r.
When r is bounded and s large, the extra low intervals at sm
and 17sm allow the shorter comparison in
[OffsetLSeventeenLast](A211384Track22OffsetLSeventeenLast.lean),
even if s divides m.

After FiniteThirteen and the core modules, run

```sh
f=A211384Track22FiniteSeventeen
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Seventeen in residue one and a uniform least-prime alternative

For fixed b,c, the condition of at most four distinct primes in
the result for seventeen can be replaced by **y ≡ 1 modulo 3**.
This includes the failed rounding test and the earlier composite
unit step under the same Peak and shared bound assumptions. See
[FiniteOneSeventeen](A211384Track22FiniteOneSeventeen.lean).

Fix b,c,t. Suppose y is sufficiently large, odd, congruent to 1
modulo 3, with Prior n, 2y < n, Q₂(y) ≤ b and a(y) ≤ c M(y).
Assume Q₂(d−1) ≤ b for proper divisors d ≥ t of y congruent
to 1 modulo 3. If y has at least five distinct prime factors,
then either its least prime p satisfies **log₂ p < 10¹¹** or
y is a prime times an integer bounded in terms of b,c,t. See
[FiniteSpread](A211384Track22FiniteSpread.lean).

Write y = pA. Use A and the two rows d, pd for A = rd, r prime
and r ≠ p. For two distinct entries within a factor of six,
removing a prime from their common factor and applying the
predecessor test again forces that prime to be 1 modulo 3.
[SpreadCover](A211384Track22SpreadCover.lean) shows that if
p ≡ 1, one column meets every such pair. If p ≡ 2, a single
upper entry meets every such pair. This limits the loss of
doubling and tripling intervals at every threshold.
[JointManyBudget](A211384Track22JointManyBudget.lean) bounds the
first thirty deletion quotients together. A geometric bound for
the rest brings the combined exponent to 9974 per block against
9975 in the lower bound. [JointManyLeast](A211384Track22JointManyLeast.lean)
then bounds the least prime independently of b,c and t outside
the exceptions above.

After FiniteSeventeen and the core modules, run

```sh
for suffix in FiniteOneSeventeen FiniteSpread
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean"
done
```

### Removing both exceptions to the least-prime bound

Fix b and c. Let y be sufficiently large and odd, y ≡ 1 modulo 3,
with Prior n, 2y < n, Q₂(y) ≤ b and a(y) ≤ c M(y).
Then its least prime factor p satisfies

    19 ≤ p,    floor(log₂ p) < 100000000000.

There is no assumption about the number of prime factors, their
multiplicities, the cofactors or the predecessors. Only the
threshold for y depends on b and c. At a binary Peak with odd
composite base z ≡ 1 modulo 3, Q₂(z) ≤ b and z sufficiently large,
if the least prime is outside this fixed range the shared bound
at a(z−1)+2 forces failure of the rounding test at z for every
positive divisor. See [FiniteAbsolute](A211384Track22FiniteAbsolute.lean).

* With at most four distinct primes, the three-interval estimate
  in [JointManyFourLeast](A211384Track22JointManyFourLeast.lean)
  gives floor(log₂ p) < 1000000100 even without a residue condition.
* For y = sz with s prime and z bounded, the rows retain the
  deletions containing s. When both p and s are 2 modulo 3,
  reciprocal products restrict the close pairs to at most two
  exceptional columns, and the upper row supplies the additional
  centers from division by three. See
  [FourBoundOneLeast](A211384Track22FourBoundOneLeast.lean).
* [SpreadInduct](A211384Track22SpreadInduct.lean) removes the
  predecessor condition by induction on the number of prime
  factors, counting repetitions. A violation at a large proper
  divisor d gives a(d) ≤ b M(d), so a bounded prime in d also
  works in y.

For every c ≥ 2 and t, a sufficiently large x with Prior n,
2x < n and Q₂(x) ≤ b gives an index t ≤ y ≤ x as above with

    y ≡ 1 modulo 6,    Q₂(y) ≤ c⁷b,    c a(y−1) < a(y) = M(y).

In particular a binary Peak with Q₂(z) ≤ b and qz sufficiently
large forces such a jump strictly before qz. This uses the even
deletion argument, paying a factor c for moving back from an
odd index in residue one. See [FiniteRise](A211384Track22FiniteRise.lean).
This earlier jump does not give a unit step.

After FiniteSpread and the core modules, run

```sh
for suffix in FiniteAbsolute FiniteRise
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean"
done
```

### Arbitrarily many earlier jumps at a common prime and quotient

Fix a quotient bound b, a lower index t, a count k+1 and any
two functions f,g on the naturals. For a binary Peak with Q₂(z) ≤ b
and qz sufficiently large, there are k+1 odd indices

    t ≤ y₀ < ... < yₖ < qz,    g(yᵢ) ≤ yᵢ₊₁,

with the **same least prime p** and the **same exact quotient d**.
Every such y is 1 modulo 3 and satisfies

    19 ≤ p,    floor(log₂ p) < 100000000000,
    Q₂(y) = d,    f(d) a(y−1) < a(y) = M(y).

For F(i) the maximum of 2 and f(0),…,f(i), the bound for d is
obtained by iterating i ↦ i F(i) seven times starting at b.
It is independent of t,k and g. The threshold for qz can depend
on all the parameters and is not effective. See
[FiniteRepeat](A211384Track22FiniteRepeat.lean).

[FiniteInside](A211384Track22FiniteInside.lean) restricts the
comparisons to the same initial segment. Six iterations give
an odd reset. For the possible residue 2, use two different
jump bounds for the even deletion argument, which requires just
one further iteration. For each of the finitely many pairs p,d,
a sufficiently late occurrence has k sufficiently spaced predecessors
of that same type, by induction on k.

[FiniteFixed](A211384Track22FiniteFixed.lean) also proves an
asymptotic criterion. For every b the indices x with Prior n,
2x < n and Q₂(x) ≤ b are bounded if and only if for every p,d
in the stated prime range, a(y)/a(y−1) is bounded at the odd
residue-one resets with this fixed least prime and quotient.
If there is any first decrease, the prefix condition itself
bounds x. Thus this equivalence alone cannot exclude that decrease.
The repeated jumps above do not yet give an earlier composite unit.

After FiniteRise and the core modules, run

```sh
for suffix in FiniteFixed FiniteInside FiniteRepeat
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean"
done
```

### One rounded quotient in place of the shared bound

At a first decrease write X = a(z), A = a(pz−1), B = a(qz−1),
K = M(pz)/X, D = M(qz)/X. Write L for the original left side.
For a positive proposal b let U,V be the two rounded quotients.
Exchange sides if necessary so that AD ≤ KB. Use the following
condition from [RidgeBound](A211384Track22RidgeBound.lean).

* If U ≥ 2K require T U ((U−K)B + AD) < L (U−K).
* If U = K require 2T K B < L.
* If U = 0 no further inequality is needed.

Then the **original** test passes at b exactly when both side
terms equal their moduli. In that case both side terms more than
double. At b = a(z−1)+2 the shared bound implies this condition,
by [RidgeShare](A211384Track22RidgeShare.lean).

Here is the estimate. If the test passes, it passes at t = max(b,X).
Let u,v be the quotients rounded at t. If u ≥ 2K, use (u−K)t ≤ A
and vt ≤ B+Dt. This gives

    uvt ≤ u B + u AD/(u−K) ≤ U B + U AD/(U−K).

The second inequality follows from K AD ≤ (U−K)(u−K)B.
For u = K the second case bound 2T K B < L follows from the
first if U ≥ 2K. Hence v cannot exceed D. This leaves both
terms at the first multiple.

If (U,V) ≠ (K,D), passing also requires

    U V b < K D X,    2b < X.

If U ≥ m K with m ≥ 2 then m² b < X. See
[RidgeProduct](A211384Track22RidgeProduct.lean) and
[RidgeSquare](A211384Track22RidgeSquare.lean).
[RidgeBase](A211384Track22RidgeBase.lean) gives another sufficient
condition using a chosen intermediate argument and either one
or both exact rounded quotients below it.

[FiniteRidge](A211384Track22FiniteRidge.lean) gives a smaller
counterexample in OMA notation if i ≥ 26 is composite, i ≤ z,
d divides a(i), the condition above holds at b = proposal a i d z,
(U,V) ≠ (K,D), and X ≤ 2b or either side at most doubles.
In particular at a Peak with semiprime base z ≥ 26 use i = z
and d = 1. The last growth condition is automatic. For a prime
power base of exponent at least two the condition on (U,V)
can also be dropped. The numerical inequality remains open.

After FiniteRepeat and the core modules, run

```sh
f=A211384Track22FiniteRidge
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Raising the least prime at the selected jumps to 31

The repeated jumps before qz can all be required to have a
common least prime **at least 31**. The upper bound on the prime,
the seven iterations giving the quotient bound, the prescribed
jump sizes and arbitrary spacing are unchanged.
See [FiniteSkipPeak](A211384Track22FiniteSkipPeak.lean).

* First assume the proper divisors d ≡ 1 modulo 3 above a cutoff
  have Q₂(d−1) ≤ B. With this assumption
  [OffsetLNineStep](A211384Track22OffsetLNineStep.lean),
  [JointFixedStep](A211384Track22JointFixedStep.lean) and
  [JointFixedPlan29](A211384Track22JointFixedPlan29.lean) exclude
  19, 23 and 29 respectively as least primes of large odd
  residue-one indices y with Q₂(y) ≤ B and a(y) ≤ c M(y).
  For y = px, divide x by each distinct prime other than p.
  When two successive remaining indices u < v are too close
  for the square estimate, a later index s has s ≥ 6pv.
  This extra space permits estimating the two quotients together.
* Let b now be the bound after seven iterations and F(b) the
  maximum of 2 and the prescribed jump factors up to b.
  Take B = F(b)b. If the predecessor hypothesis fails at d,
  then Q₂(d) ≤ b and a(d) > F(b)a(d−1), giving a smaller exact
  reset that also meets the required jump size. Induct on the
  length of a prime factorization to obtain the selected jump.
  This need not preserve the original least prime. See
  [FiniteLift](A211384Track22FiniteLift.lean) and
  [FiniteSkip](A211384Track22FiniteSkip.lean).

This does not exclude 19, 23 or 29 at every reset or force
a failed rounding test. After FiniteRidge and the core modules,
run

```sh
for suffix in JointFixedPlan JointFixedPlan23 JointFixedTrial JointFixedGap JointFixedAdjacent JointFixedFollow JointFixedChain JointFixedHead JointFixedPrice JointFixedAvoid JointFixedStep JointFixedMid29 JointFixedPlan29 OffsetLNineStart OffsetLNineLast OffsetLNineMiddle OffsetLNineNear OffsetLNineTrial OffsetLNineGap OffsetLNineScale OffsetLNineResidue OffsetLNineFar OffsetLNineChain OffsetLNinePrice OffsetLNineStep FiniteLift FiniteSkip FiniteSkipPeak
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean"
done
```

### Removing the extra rounding hypothesis for semiprime bases

For a Peak with z ≥ 26 semiprime, the one-sided condition at
b = a(z−1)+2 alone implies an earlier composite unit. Both
rounded quotients may equal their first multiples. In fact
at any positive b satisfying the condition, the original
rounding inequality fails. See [StepLoss](A211384Track22StepLoss.lean)
and [FiniteStep](A211384Track22FiniteStep.lean).

* Under Prior n, Q₂(x) ≥ 5 for 19 ≤ x and 2x < n. The last
  exception at x = 18 has Q₂(18) = 4. Nine comparisons cover
  19 through 129. At a first later low quotient every odd factor
  d > 1 leaves y = x/d < 19 with Q₂(y) ≤ 4. For odd prime d,
  only y = 1,2,4,8 are possible. Thus for odd x the modulus is 1,
  and for x = 2v the modulus is at most 3a(v). The greedy step
  gives a(x) ≤ 4M(x), forcing a(4v) ≤ 48a(v) in the even case.
  But Q₃(26) > 48 transfers to the first multiple of 26 at least
  v, which is at most 4v/3 for v ≥ 65. See
  [StepFive](A211384Track22StepFive.lean).
* For odd semiprime z ≥ 40, M(z) ≤ 4a((z−1)/2) ≤ 4a(z−1)/5.
  For z = 2r ≥ 40 use M(z) ≤ 3a(r) ≤ 4a(r−1) and the same
  doubling estimate. Thus 5a(z) ≤ 9a(z−1), also checked directly
  through 39. See [StepSemi](A211384Track22StepSemi.lean).
* Under the one-sided condition, passing requires
  (z−1)a(z) > 2(z−2)a(z−1) by [RidgeRatio](A211384Track22RidgeRatio.lean).
  This contradicts the semiprime bound for z ≥ 11.
  More generally if z ≥ 5 and the base at most doubles, passing
  requires p,q ≥ z, exactly one available multiple below G,
  and a(pz−1) < a(p(z−1))+a(p) with the same inequality for q.
  See [RidgeSlot](A211384Track22RidgeSlot.lean) and
  [RidgeInterior](A211384Track22RidgeInterior.lean).

Existence of a proposal meeting the one-sided condition remains
open. After FiniteSkipPeak and the core modules, run

```sh
f=A211384Track22FiniteStep
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Exact doubling is impossible under the one-sided bound

Let p,q,z be a Peak with z ≥ 26 composite. Assume the one-sided
inequality at b = a(z−1)+2. Then **some earlier composite proposal
fails the original test if and only if at least one of the three
terms at z, pz, qz at most doubles**. In this case every positive
divisor at z gives a failure and z itself is a unit step. If all
three jumps more than double, both side terms equal their greedy
moduli and every positive argument passes. See
[StepTest](A211384Track22StepTest.lean) and
[FiniteStrict](A211384Track22FiniteStrict.lean). The one-sided
inequality and the exclusion of simultaneous jumps are open.

Here is the proof for the remaining possibility X ≤ 2Y, where
X = a(z), Y = a(z−1). Suppose the original test passes at any
positive b meeting the one-sided bound. Then p,q ≥ z. Put
K = Q_p(z), U = Q_p(z−1), V = Q_q(z−1).

* [StepSix](A211384Track22StepSix.lean) gives Q₂(x) ≥ 6 for
  x ≥ 23 and 2x < n under Prior n. For a first exception past
  242 only 1,2,4,8,16 remain after deleting an odd prime. The
  estimate at 3 times 36 rules out the even case.
* [StepInside](A211384Track22StepInside.lean) now gives
  a(qz−1) ≥ 2a(q)Y. For even z use the earlier product with
  base 2 and multipliers (q+1)/2, z−1. For odd z use base 4
  and multipliers u,(z−1)/2, where u is odd and 2u = q±1.
  Since a(pq) ≤ K a(q), this gives (2Y−1)K < 2YU.
  The p side more than doubles, hence X ≥ 2Y.
* For X = 2Y, the positive difference a(pz)−2a(p(z−1))
  is divisible by a(p) and 3. Indeed 3 divides Y since either
  z or z−1 is even. Also a(p) is 1 modulo 3. Thus the difference
  is at least 3a(p). Since 2K ≤ 3U, the previous-row inequality
  K V Y < U V Y + K a(q) now gives a(p)V < U a(q).
  Exchanging p,q is a contradiction. See
  [StepOppose](A211384Track22StepOppose.lean) and
  [StepStrict](A211384Track22StepStrict.lean).

If z has at most two distinct prime factors and the test passes,
write z = rtx with primes r < t and 1 < x. Both Q_r(tx) = Q_r(x)
and Q_t(rx) = Q_t(x) hold and G(r,t,x) = H(r,t,x) = 1. Also
a(rx) > 2a((r−1)x) and a(tx) > 2a((t−2)x), with t−1 in place
of t−2 when r is odd. These additional necessary conditions
in [StepPair](A211384Track22StepPair.lean) are included in
JumpThree, so its negation also suffices for a failed test.

After FiniteStep and the core modules, run

```sh
f=A211384Track22FiniteStrict
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Three further prime divisors at each of the earlier odd jumps

In the binary result with repeated jumps at a fixed least prime
p ≥ 31, each selected y can also be required to have three
further prime divisors q,r,s satisfying

    2p < q,    2q < r,    2r < s,    2r < pq,
    r⁶ < 524288 p⁵ q⁶,    y = psx,    x ≥ w.

Here w is an arbitrary prescribed lower bound. The primes
q,r,s may depend on the selected y. See
[FiniteSpans](A211384Track22FiniteSpans.lean).
If y is a bounded cofactor times one unbounded prime then
all four primes can be required to divide the bounded cofactor,
by [FourBoundOneSmall](A211384Track22FourBoundOneSmall.lean).

The new inequality in [FourBoundOneSquare](A211384Track22FourBoundOneSquare.lean)
compares two remaining indices u ≤ v after prime deletions.
If u ≥ 10000, 2v+100 ≤ pu, 2pv < n, Prior n holds,
and the doubling quotients at u,v,pu,pv are all at most B,
then

    v⁶ ≥ 524288 p⁵ u⁶   implies   Q_p(u)² ≤ B^(5p+7) Q_p(v).

It uses the same quotient at the half index of pu to compare
growth on three intervals. The last interval pays for the first
one twice and the middle one once. Applying this estimate to
the ordered list of deletions forces an exceptional pair in
[FourBoundOnePrime](A211384Track22FourBoundOnePrime.lean).
The resulting inequalities do not exclude the remaining primes.

After FiniteStrict and the core modules, run

```sh
f=A211384Track22FiniteSpans
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### A fourth reset or a lower bound involving the top multiplier

Suppose z ≥ 26 at a Peak, the one-sided bound holds at
b = a(z−1)+2 and the original rounding test passes there.
Let j = floor((G−1)/C) and m = a(pqz)/M(pqz). Then either
**j = m = 1**, so the top term also equals its modulus, or

    4 j b < m a(z),    2 j² (z−2) b < m a(z) (z+2j).

In particular, if z is composite, j ≥ 2 and a(z) ≤ 4b,
the one-sided bound implies a failed test at z and a smaller
composite unit. See [FiniteJump](A211384Track22FiniteJump.lean).

Use K,D,A,B,U,V as in the one-sided bound and order by AD ≤ KB.
[StepOrigin](A211384Track22StepOrigin.lean) proves
(z−2)a(pq) ≤ KB even when p = 2 and z is even, by scaling
a(2q) by floor((z−1)/2). If either rounded quotient is at its
first multiple, [StepFirst](A211384Track22StepFirst.lean) gives
2G > 3T, hence j = 1. Otherwise write V = vD with v ≥ 2.
Then A < Ub and B < vDb. Since (U−K)b ≤ A the one-sided
inequality yields T U (B+Db) < L, with L the original left
side. Bounding L from above first by the previous rows and
then by H K D a(z) gives the two necessary conditions in
[StepBranch](A211384Track22StepBranch.lean).

    j (z−2) < v (z+2j),    2 j v b < m a(z).

Eliminating v gives the bounds above. The one-sided inequality
and the exclusion of these two alternatives remain open.

After FiniteSpans and the core modules, run

```sh
f=A211384Track22FiniteJump
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Two prime factors congruent to two modulo three

For fixed b,c and sufficiently large odd y ≡ 1 modulo 3 with
Prior n, 2y < n, Q₂(y) ≤ b and a(y) ≤ c M(y), there are primes
q,r,s with q < r, r dividing y, qs dividing y, q ≡ s ≡ 2 modulo 3.
If q = s, then q is bounded in terms of b. For a binary Peak,
every earlier jump in the result of FiniteSpans can be chosen
to have this property, with a common bound on repeated q. See
[FiniteColor](A211384Track22FiniteColor.lean).

The main step is that q can be chosen smaller than another prime
factor. Suppose every prime factor except possibly the largest
is 1 modulo 3. Write y = pA with p the least prime, and sort the
deletions d = A/r, r prime different from p. Use the indices pd,
then A. At every sufficiently large such index i after the first,
the low predecessor gives a low quotient at (i−1)/3. This forces
spacing by a factor of six and, putting F(i) = Q₂(⌈i/2⌉), yields

    F(i)² ≤ b² F(j)

for successive large indices i < j by
[FourBoundOneShift](A211384Track22FourBoundOneShift.lean).
Choose m with 2^(m+1) < p ≤ 4·3^m. Then

    F(pd)^(m+1) Q_p(d) ≤ b^(3(m+1)+1) F(j)^(m+1),
    F(A)^(m+1) ≤ b Q_p(A).

Telescoping bounds the first large deletion, then the next one.
[FourBoundOnePureFinal](A211384Track22FourBoundOnePureFinal.lean)
removes the condition on the predecessors by induction on the
number of factors. The second occurrence follows by factoring y/q.
This leaves the case of at least two such occurrences open.

After FiniteJump and the core modules, run

```sh
for suffix in FourBoundOnePureFinal FiniteColor
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean"
done
```

### A strictly smaller quotient before a maximal first decrease

Write Q_p(i) = a(pi)/a(i), m(i) = a(i)/M(i). At a Peak with
p odd or z odd, there exists q ≤ y < qz with Q_p(y) < Q_p(z).
If z is composite then 2q ≤ y. More precisely, either

* y = qz−1 and the denominator of Q_p(qz)/Q_p(z) divides m(qz), or
* y = qx, z = rx with r prime different from q.

This needs no rounding hypothesis. Indeed maximality gives
Q_p(qx) ≤ Q_p(z) at all such deletions. If all are equal,
[LevelBefore](A211384Track22LevelBefore.lean) shows by taking
the gcd of the deletion quotients that the denominator divides
m(qz). Thus a(pqz) ≤ Q_p(z)(a(qz)−M(qz)) ≤ Q_p(z)a(qz−1).
Strict growth proves the claim. See
[LevelAlternative](A211384Track22LevelAlternative.lean).

If z ≥ 26 is composite and the one-sided condition holds at
a(z−1)+2, then either the rounding test fails at z, giving an
earlier composite unit, or the second alternative holds with

    Q_p(x) ≤ Q_p(qx) < Q_p(z),    Q_p(z) ∤ m(pqz) Q_p(qx).

For p = 2, odd z and q ≥ 23 (q ≥ 12 for composite z), Q₂(z) ≥ 7.
For fixed b and sufficiently large q, if Q₂(z) ≤ b, the earlier
odd minimum can now be taken ≤ b−1. At that minimum y, deletion
of any prime except possibly one preserves Q₂(y) = c. With no
exception m(2y) = gcd(m(y), c). With an exception p, write y = px.
Then x is below the threshold of the minimum, Q₂(x) < c and

    m(2y) = gcd(c, a(y)/CoreMod(p,y), Q_p(2x)),

where CoreMod takes the lcm over proper divisors divisible by p.
See [LevelSplit](A211384Track22LevelSplit.lean) and
[FiniteLevel](A211384Track22FiniteLevel.lean). The earlier lower
quotient alone does not give a composite unit.

After FiniteColor and the core modules, run

```sh
f=A211384Track22FiniteLevel
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### A prime strictly between the smallest and largest

Fix b,c. Every sufficiently large odd y ≡ 1 modulo 3 with
Prior n, 2y < n, Q₂(y) ≤ b and a(y) ≤ c M(y) has prime factors

    p < q < r,    q ≡ 2 modulo 3.

This also holds at every member of the lists in FiniteSpans. See
[FourBoundOneInterior](A211384Track22FourBoundOneInterior.lean).

Write y = pA for the least prime p. Suppose there is no such
interior prime. Among the ordered deletions d = A/r with r ≠ p,
all except possibly the first then have pd ≡ 1 modulo 3.
At such centers the fifth-power estimate of
[FourBoundOneTwinRate](A211384Track22FourBoundOneTwinRate.lean)
gives Q_p(d) ≤ b^(2k+2) F(pd)^(k+1) for the selected k,
where F(i) = Q₂(⌈i/2⌉). In the reverse direction use a flexible
choice of odd multiples of indices from ⌈pd/2⌉ to 2(pd−1)/3.
[FourBoundOneFlexPack](A211384Track22FourBoundOneFlexPack.lean)
allows length ratios of 2.502 then 2.002 for the successive
doublings. This covers every prime p ≡ 2 modulo 3 above 29.
The remaining cases at 19, 23 and 29 use the earlier fixed
prime results. The argument leaves open the possibility of
an interior prime in the specified residue class.

After FiniteLevel and the core modules, run

```sh
for suffix in FourBoundOneTwinFinal FourBoundOneInterior
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean"
done
```

### Comparing three earlier increases at a two-prime base

At a Peak write z = rsx ≥ 26 with primes r < s, x > 1, and
suppose r,s are the only prime factors of z. Assume the one-sided
condition at a(z−1)+2. For each d in {x,rx,sx} put

    I(d) = Q_p(qd)/Q_p(d) = a(pqd) / value(p,q,d).

All three are at least one by minimality. If the rounding test
passes, then **I(rx) I(sx) ≤ I(x)**. Thus strict reverse inequality
proves a failed test at z and a smaller composite unit. This uses
only earlier terms to compare the three increases. See
[FiniteFace](A211384Track22FiniteFace.lean).

Indeed the large jumps already proved imply a(z) = lcm(a(rx),a(sx)).
The same formula holds with x replaced by px and by qx. The
deletion at p in pz is redundant because both terms forming
a(z) divide terms in the remaining pair. The same argument at
the top gives M(pqz) = lcm(a(rpqx),a(spqx)), even for repeated
primes. At each of x, px, qx the prior inequality now forces
Q_r(su) = Q_r(u) and gcd(Q_r(u), Q_s(u)) = 1. Hence

    value(p,q,z) value(p,q,x) = value(p,q,rx) value(p,q,sx).

By [FaceCompare](A211384Track22FaceCompare.lean), the desired
inequality is exactly maximality against the pair r,s at pqx.

Equality gives a second Peak at r,s,pqx. If I(x) = 1 then
I(rx) = I(sx) = 1. In that case Q_r(pqx) Q_r(x) = Q_r(px) Q_r(qx),
with the analogous identity at s. The gcd at pqx exceeds one,
so a prime must divide Q_r(px) and Q_s(qx), or the other diagonal.
This excludes p = q. If we choose a Peak preferring a base with
three distinct primes whenever possible, then every prime factor
of x must also lie in {p,q}. See
[FaceCrossed](A211384Track22FaceCrossed.lean) and
[FaceSupport](A211384Track22FaceSupport.lean).
The possibility I(x) > 1 remains open.

After FourBoundOneInterior and the core modules, run

```sh
f=A211384Track22FiniteFace
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Two distinct prime factors congruent to two modulo three

Fix b,c. If y ≡ 1 modulo 3 is odd and sufficiently large, Prior n
holds, 2y < n, Q₂(y) ≤ b and a(y) ≤ c M(y), then y has prime
factors p < q < r with q ≡ 2 and at least one of p,r ≡ 2 modulo 3.
In particular a repeated copy of one prime is insufficient.
[FourBoundOneSoloFinal](A211384Track22FourBoundOneSoloFinal.lean)
also gives the conclusion at every selected jump in FiniteSpans.

For a least prime P ≡ 1 modulo 3, write y = PA. If only one
distinct prime factor is 2 modulo 3 then among ordered deletions
d of A at most one has Pd ≡ 2. Use exponents k,j,m satisfying

    P ≤ 6·5^k,    P ≤ 4·3^j,    2(k+1)+(j+1) ≤ 2m.

At ordinary indices the square estimate halves the previous
exponent and the new bound adds k+1. At the exceptional index
add j+1 without halving. The sum fits the terminal estimate
because A itself is 1 modulo 3. The case P = 31 uses five
flexible doubling comparisons. If P itself is 2 modulo 3, use
the interior prime from the preceding result on residue classes.

After FiniteFace and the core modules, run

```sh
f=A211384Track22FourBoundOneSoloFinal
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Testing an offset at x instead of rsx

Use the two-prime base z = rsx ≥ 26 as in FiniteFace, with the
one-sided condition at a(z−1)+2. Let t = kx+1 with k,d > 1,
6kt ≤ pr and 4kdt ≤ qs. Passing the rounding test requires

    Q_s(x) Q_r(x) Q_k(d) a(x) < Q_s(px) Q_r(qx) a(t).

For p = r and q = s this simplifies to Q_k(d) a(x) < a(t).
In each case a weak reverse inequality gives a failed test at z
and an earlier composite unit by
[FiniteFaceOffset](A211384Track22FiniteFaceOffset.lean).

The proof uses the exact identity

    Q_s(x) Q_r(x) value(p,q,z) = Q_s(px) Q_r(qx) value(pr,qs,x)

from [FaceRectangle](A211384Track22FaceRectangle.lean), then
the earlier product comparison offset_ratio at pr,qs,x.
When p = r and q = s, the same loss occurs for r²,s²,x.
The product is unchanged, so this is still a conditional test.

After FourBoundOneSoloFinal and the core modules, run

```sh
f=A211384Track22FiniteFaceOffset
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Two primes above the least factor or a bounded exception

Under the same assumptions on y as in FourBoundOneSoloFinal,
there is either a prime divisor congruent to 2 modulo 3 below
2^56, or two distinct prime divisors congruent to 2 modulo 3
strictly above the least prime factor. The conclusion holds at
every selected jump in the corresponding list for a binary Peak.
See [FourBoundOneDualFinal](A211384Track22FourBoundOneDualFinal.lean).

For a least prime P ≡ 2 and just one other prime of that residue,
let F(i) = Q₂(⌈i/2⌉). For the three successive indices X,Z,Y
around the exceptional deletion, with X,Y ≡ 1 modulo 3, the
key estimate under the spacing and quotient bounds is

    F(X)² F(Z) ≤ b⁶ F(Y).

[FourBoundOneDualRange](A211384Track22FourBoundOneDualRange.lean)
places two copies of F(X) across Z, then transfers through a
tripling quotient. At Y = 3v+1 use an odd multiple of ⌈Z/2⌉
and then five times ⌊3v/5⌋. This allows the exponent condition
3(k+1)+(j+1) ≤ 2m for m = ⌊log₂ P⌋ ≥ 56, with P ≤ 6·5^k
and P ≤ 4·3^j. It leaves the smaller primes open.

After FiniteFaceOffset and the core modules, run

```sh
f=A211384Track22FourBoundOneDualFinal
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Locating a strictly lower quotient at a composite

Take a Peak p,q,z with z composite, p ≤ q and either p ≠ 2 or
z odd. Then there is a composite i with 2q ≤ i < qz and
Q_p(i) < Q_p(z). Either i is qz−1 or qz−2, or i divides qz,
q divides i and 2i ≤ qz. This is
[LevelComposite](A211384Track22LevelComposite.lean).
In the predecessor case of level_alternative the multiplier at
qz is at least two. Thus a(qz) ≤ 2a(qz−1) and Q_p(z) ≤ a(qz−1).
If qz−1 is prime the unit step there permits moving back one more.

Let D be the reduced denominator of Q_p(qz)/Q_p(z). For any
positive multiple b of D and 0 < i < q, [LevelAll](A211384Track22LevelAll.lean)
gives

    b (Q_i(pz) + q−i) ≤ (b−1) Q_q(z).

Indeed Q_q(pz)/Q_q(z) ≤ (b−1)/b and successive quotients at pz
increase by at least one. Also Q_p(j) < Q_p(z) throughout the
interval j < qz with b a(j) ≥ (b−1) a(qz).
One may use the requirement computed from M(pqz) as b.

For z ≥ 26 composite assume the one-sided condition at a(z−1)+2
and that the original rounding test passes there. Assume p ≠ 2
or z odd, now with no ordering condition. For every b > 0
**violating** the displayed inequality at i = q−1 there must be
a prime r ≠ q and a composite x with z = rx such that

    Q_p(d) ≤ Q_p(qd) ≤ Q_p(qx) < Q_p(z)    for all d | x, d > 1,
    Q_p(z) does not divide b Q_p(qx).

Otherwise PrevCharge.payment gives D | b since a(qz) = M(qz).
The semiprime exclusion makes x composite. With b = 1 this
family is always required in at least one orientation. Its absence
forces an earlier composite unit by [FiniteRoom](A211384Track22FiniteRoom.lean).
A lower quotient alone still does not imply a unit step.

### Removing the bounded residue exception

The alternative involving 2^56 in FourBoundOneDualFinal can
be dropped. Under the same hypotheses there are **two distinct
prime factors congruent to 2 modulo 3 strictly above the least
prime factor**. This also holds at each selected binary jump.
See [FourBoundOneOmniFinal](A211384Track22FourBoundOneOmniFinal.lean).

If the least prime p is itself 2 modulo 3 it suffices to handle
p ≥ 41. [FourBoundOneOmniRate](A211384Track22FourBoundOneOmniRate.lean)
chooses exponents with 3(k+1)+(j+1) ≤ 2m and
7·3^⌊m/2⌋ ≤ 5p. For y = pA this permits the tripling estimate
at ⌊17A/25⌋. [FourBoundOneOmniTail](A211384Track22FourBoundOneOmniTail.lean)
also handles a last exceptional deletion by fitting a shorter
power of the doubling quotient together with an initial factor.

After FourBoundOneDualFinal and the core modules, run

```sh
for suffix in FiniteRoom FourBoundOneOmniFinal
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Strict exchanges and the differences at prime deletions

Among Peaks at the first product choose one with z as large as
possible. Then for **every** prime r < q with z = rx and either
p ≠ 2 or r ≠ 2,

    Q_p(qx) < Q_p(z).

Equality gives another Peak on the larger base qx.
See [WideChoice](A211384Track22WideChoice.lean).

Suppose z ≥ 26 is composite, the one-sided bound at a(z−1)+2
holds and the test passes. If Q_p(z) is a prime power, some
prime divisor r ≥ q of z leaves z/r composite, hence 4q ≤ z.
If both Q_p(z) and Q_q(z) are prime powers, their attaining
primes are distinct and **2pq ≤ z**. Indeed each attaining
deletion preserves its own quotient and does not preserve the
other. A residual factor larger than one is required by the
semiprime exclusion. See [WideBoth](A211384Track22WideBoth.lean).

For arbitrary quotients put U = Q_p(z). Then U divides every
common multiple of U−Q_p(x) over z = rx, r prime different
from p. Each difference is positive if all these r are below q.
This follows because the reduced contribution Q_p(x)/G(p,r,x)
divides both U and Q_p(x) and the contributions have lcm U.

In particular, for z = rsx with only two distinct primes r < s,
x > 1, s < q and either p ≠ 2 or r ≠ 2, put V = Q_p(rx) and
W = Q_p(sx). Then

    V + W + gcd(U−V,U−W) ≤ U + Q_p(x).

Use U Q_p(x) = V W from FaceCase. The product of the positive
differences is at least U times their gcd. Failure of any of these
necessary bounds gives descent in [FiniteWide](A211384Track22FiniteWide.lean).

### The least prime avoids every fixed-prime exclusion

The selected binary jumps in finite_omni_shaped can be chosen
with a common least prime p for which Skip p fails. Here Skip p
means that FixedStep p b c holds for every b,c. The selection
uses finite_skip_binary with the predicate Skip itself. In
particular **p ≥ 37, p ≠ 41 and p ≠ 47**. The conclusion keeps
the same size, spacing, prime-factor and residue requirements.
See [FiniteObstruction](A211384Track22FiniteObstruction.lean).

[OffsetLThirtyStep](A211384Track22OffsetLThirtyStep.lean) excludes
31 by estimating two consecutive deletion quotients together,
using a low doubling quotient at the earlier third. For 41 and
47, [JointFixedSeal](A211384Track22JointFixedSeal.lean) combines
bounds with exponents 3/2, 8/5 and 5/2 to cover blocks of up to
three deletions. [JointFixedFortyStep](A211384Track22JointFixedFortyStep.lean)
then supplies the two fixed-prime exclusions. The larger primes
remain open.

After FourBoundOneOmniFinal and the core modules, run

```sh
for suffix in JointFixedPower JointFixedPowerGap JointFixedShortBase JointFixedShortCube JointFixedFifth JointFixedFifthFit JointFixedMediumCube JointFixedBetterPack JointFixedWiderGap JointFixedShortFifth JointFixedShortEight JointFixedForty JointFixedPairGap JointFixedInner JointFixedOuter JointFixedSeal JointFixedFortyChain JointFixedFortyThreshold JointFixedFortyStep OffsetLThirtyStart OffsetLThirtyRoute OffsetLThirtyFour OffsetLThirtyMiddle OffsetLThirtyLast OffsetLThirtyStep FiniteWide FiniteObstruction
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Comparing opposite prime deletions and forcing a square divisor

Suppose a Peak has composite z ≥ 26, both Q_p(z) and Q_q(z) are
prime powers, the one-sided bound holds at a(z−1)+2 and the test
passes there. Write I(u,v,x) = Q_u(vx)/Q_u(x). Without any
restriction on the number of prime factors of z there must exist
distinct primes r,s with r ≠ p, s ≠ q and z = rsx, x > 1 such that

    Q_p(sx) = Q_p(z),    Q_q(rx) = Q_q(z),
    I(p,q,x) ≤ I(p,r,x) ≤ I(r,s,x),
    a(prx) a(qsx) ≤ a(z) a(pqx).

The first line comes from the two prime-power deletions.
For the second, the unchanged quotient at rx implies
Q_p(qrx) = Q_p(rx), so minimality bounds Q_p(qx) by Q_p(rx).
Likewise Q_r(px) ≤ Q_r(psx) = Q_r(sx).
See [WideChain](A211384Track22WideChain.lean).
The last line compares the peak with r,s at pqx. Equality
gives a second Peak by [WideMerge](A211384Track22WideMerge.lean).

Now choose a Peak preferring three distinct primes in the base.
If z still has only two distinct primes, I(r,s,x) = 1.
The earlier comparisons become equalities, including the last
line above. The second Peak forces every prime divisor of x to
lie in {p,q}. Each also lies in {r,s}. Thus **p² divides z or
q² divides z**. Failure gives a smaller composite unit by
[FiniteOverlap](A211384Track22FiniteOverlap.lean). The two
prime-power assumptions and the one-sided bound remain necessary
for this argument as written.

After FiniteObstruction and the core modules, run

```sh
f=A211384Track22FiniteOverlap
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### The second base gives a test with one prime power

Keep the preference for a base with three distinct prime factors.
Suppose z ≥ 26 is composite with at most two distinct prime
divisors, neither p² nor q² divides z and **only Q_p(z) is
required to be a prime power**. If the one-sided bound holds
and the original test passes, there is an attaining prime r ≠ p
with z = rx, x composite, and a Peak p,r,qx with

    a(qx) ≠ M(qx).

Otherwise the reset at qx forces Q_q to be unchanged on the
opposite deletion. This recovers the two equalities used above.
See [WideExit](A211384Track22WideExit.lean).
The one-sided bound at this second Peak therefore forces a
failed test there. Even if qx is small, the unit step at qx
would require qx ≥ 26 by [WideTiny](A211384Track22WideTiny.lean).
The combined implication is [FiniteSecond](A211384Track22FiniteSecond.lean).

The least prime of the selected binary jumps now satisfies
**p ≥ 53** by [FiniteFifty](A211384Track22FiniteFifty.lean).
[OffsetLWideStep](A211384Track22OffsetLWideStep.lean) excludes
37 and 43 using the wider block of consecutive deletions.

After FiniteOverlap and the core modules, run

```sh
for suffix in OffsetLWideFit OffsetLWideFour OffsetLWideRoute OffsetLWideMiddle OffsetLWideShort OffsetLWideReplace OffsetLWideLast OffsetLWidePack OffsetLWideBound OffsetLWideHalf OffsetLWideCube OffsetLWideStep FiniteSecond FiniteFifty
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Selecting the peak before applying the bound

[WidePick](A211384Track22WidePick.lean) chooses a Peak as follows.
First prefer a base with at least three prime factors counted with
multiplicity and a(z) ≠ M(z). Otherwise prefer three distinct
prime factors. The first preference makes a second one-sided
bound unnecessary.

Suppose at this selected Peak that z ≥ 26 is composite, neither
p² nor q² divides z, z has at most two distinct prime divisors
and the one-sided bound holds at a(z−1)+2. Passing the test
requires **all** of the following.

* Neither p nor q divides z. Neither Q_p(z) nor Q_q(z) is a
  prime power.
* Write z = rsx with r < s prime and x > 1. Both
  Q_p(qrx) and Q_p(qsx) are strictly below Q_p(z), and likewise
  with p,q exchanged. Both mixed difference bounds from WideGap
  apply, with no size comparison between the two pairs of primes.

[WideShared](A211384Track22WideShared.lean) obtains an unchanged
deletion quotient from a shared prime. For disjoint primes a
non-strict exchange gives a second Peak. Its base must reset,
so [WideApart](A211384Track22WideApart.lean) recovers an opposite
exchange. The two new bases cannot both avoid a third prime.
[FinitePick](A211384Track22FinitePick.lean) gives a failed test
and an earlier unit if any necessary condition fails. The case
of strictly smaller exchange quotients remains open.

### Two interior factors and a least prime at least 61

In the odd residue-one result the two distinct prime factors
congruent to two modulo three can both be chosen **strictly
between the smallest and largest prime factors**. See
[FourBoundOneInterFinal](A211384Track22FourBoundOneInterFinal.lean).
This holds on every selected binary jump. The common least
prime is at least 61 by [FiniteSixty](A211384Track22FiniteSixty.lean),
using the exclusions at 53 and 59 in
[JointFixedRangeStep](A211384Track22JointFixedRangeStep.lean).

After FiniteFifty and the core modules, run

```sh
for suffix in FourBoundOneInterFinal OffsetLSixLast OffsetLSixPack OffsetLSixBound OffsetLSixFifth OffsetLSixHalf OffsetLSixEight JointFixedFiftyCube JointFixedFiftyMiddle JointFixedRange JointFixedRangeGap JointFixedRangePlan JointFixedRangeChain JointFixedRangeStep FiniteSixty FinitePick
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A strictly smaller large jump for an odd prime times a square

Let r,s be primes, z = sr² ≥ 26 and z < n with Prior n.
If a(z) > 2a(z−1), then for every d > 1 with r²−1 = ud
and either s odd or u odd,

    2(r−1) Q_s(d) < r Q_s(r).

Indeed the reset at z forces Q_s(r²) = Q_s(r). Compare the
predecessor with a(s(r²−1)) and use (r−1)a(r²) ≤ r a(r²−1).
See [SpanDivisor](A211384Track22SpanDivisor.lean).

For **odd s** one also has r ≥ 24 and a smaller large jump

    a(r+1) = M(r+1) > 2a(r).

In particular, r+1 cannot be a semiprime. To see the strict
inequality put X = a(r) and Y = a(r²−1). By comparison at
(r−1)(r+1) one has Y a(sr) ≤ a(z−1) a(r+1). Thus
2YX < (Y+X) a(r+1) since a(r²) ≤ Y+X. For r ≥ 24,
[SpanMargin](A211384Track22SpanMargin.lean) gives Y ≥ 2X²
by using the base 4 and the doubling bounds at r−1 and r+1.
Hence a(r+1) ≥ 2X. Equality is impossible modulo three.
[SpanDouble](A211384Track22SpanDouble.lean) covers smaller primes.
At a Peak with the one-sided bound, failure of these necessary
conditions gives an earlier composite unit by
[FiniteSpan](A211384Track22FiniteSpan.lean). The smaller jump
on its own does not imply a unit step.

### Further exclusions of common least primes

[FiniteSeventy](A211384Track22FiniteSeventy.lean) now gives
**p ≥ 73** at the selected binary jumps. The cases 61 and 67
use [OffsetLSevenStep](A211384Track22OffsetLSevenStep.lean),
and 71 uses [JointFixedHighStep](A211384Track22JointFixedHighStep.lean).

After FinitePick and the core modules, run

```sh
for suffix in OffsetLSevenHalf OffsetLSevenCube OffsetLSevenBorder OffsetLSevenUpper OffsetLSevenPack OffsetLSevenFit OffsetLSevenThird OffsetLSevenMiddle OffsetLSevenShort OffsetLSevenStep JointFixedSeventyBound JointFixedSeventyCube JointFixedSeventyMiddle JointFixedSeventyAnchor JointFixedSeventyEarly JointFixedSeventyPack JointFixedSeventyWide JointFixedSeventyShort JointFixedHighPlan JointFixedHighChain JointFixedHighStep FiniteSeventy FiniteSpan
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A composite comparison at a minimal divisor of each large jump

Assume Prior n and 3 ≤ z < n with a(z) > 2a(z−1).
Choose a divisor w of z with the same property and no proper
divisor ≥ 3 with this property. For **every** factorization
w = ty with t > 1, y ≥ 3, we have Q_t(y−1) < Q_t(y).
If y ≥ 28 there is a composite i ≥ 26 among y−1,y−2 with

    Q_t(i) < Q_t(y).

Indeed a(y) ≤ 2a(y−1). If y−1 is prime then a(y−1) = a(y−2)+1
and both a(y) and a(y−2) are multiples of three. Thus even
a(y) ≤ 2a(y−2). The strict jump at w gives the result.
For t the least prime factor of w, the complementary y is
composite with y ≥ t² and y ≥ 28. See
[SpanBack](A211384Track22SpanBack.lean) and
[SpanLeast](A211384Track22SpanLeast.lean).

If z has at most two distinct prime factors then w = rtx with
r < t prime and x > 1. For y = tx the comparison becomes
Q_r(i) < Q_r(x) = Q_r(y), with x < i. Also
Q_t(rx−1) < Q_t(x) = Q_t(rx). At the first j > x with
Q_r(j) below b = Q_r(x), the greedy multiplier m satisfies

    (b−Q_r(j)) m < b.

If j ≥ rx this first j is composite and its step is **greater
than one**. This is a limitation on using the first drop itself
as the desired unit witness. See [SpanInner](A211384Track22SpanInner.lean).

For z = tr^(k+1), t an odd prime and k ≥ 1, put x = r^k and
d = (rx−1)/(r−1). Then 2(r−1)a(x) < r a(d) and Q_t(d) < Q_t(x).
For k = 1 one also has 2a(t(r−1)) < a(tr) and
10a(t(r−1)) < 9a(tr−1) by [SpanLeft](A211384Track22SpanLeft.lean).

All three indices z,pz,qz at a passing Peak with the one-sided
bound must satisfy the applicable conditions in
[FiniteDeletion](A211384Track22FiniteDeletion.lean). If any
condition fails the same proposal gives descent. The three
indices may share the very same minimal divisor, so the
conditions alone do not yet yield a contradiction.

After FiniteSpan and the core modules, run

```sh
f=A211384Track22FiniteDeletion
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### The whole last block and the successor of the base

At a Peak with z ≥ 26, suppose the one-sided condition holds
at a positive proposal and the original test passes there. Write
N = pqz, R = Q_p(qz) and U = Q_p(z). Throughout q(z−1) ≤ i < qz,

    2(z−1) R < z Q_p(i),    2T(z−1) U < Gz Q_p(i).

Also 2(z−1)a(N)a(qz−1) < z a(N−1)a(qz). Indeed the previous
row P = Q_p(z−1)Q_q(z−1)a(z−1)+a(pq) satisfies

    2T U a(qz−1) < G P,     (z−1) P ≤ z a(pi).

The latter uses a(pi) ≥ (z−1)a(pq). If p < z, then a(pq) ≤ a(i).
Cancelling G using G ∣ U yields **2R ≤ Q_p(i) and U ≤ Q_p(i)**.
See [SpanBlock](A211384Track22SpanBlock.lean).

For all p, a single Q_p(i) ≤ U in this block forces j = 1
and a(N) = M(N) by [SpanRange](A211384Track22SpanRange.lean).
If p < z, this also forces G = 2T. If 6(z+1) ≤ p and 2(z+1) ≤ q
then it forces

    2(z−1)a(z) < z a(z+1),

so z+1 is neither prime nor semiprime. To prove it, round pz
and qz up to multiples of z+1, using an odd multiplier on
the first side. Their product divided by z+1 lies below N.
The earlier comparison gives U a(z) < R a(z+1) by
[SpanForward](A211384Track22SpanForward.lean).

Failure of any of these required conditions gives descent in
[FiniteRoof](A211384Track22FiniteRoof.lean). The known low
quotient at a proper divisor of qz is outside the final block.
Its existence does not directly contradict these bounds.

After FiniteDeletion and the core modules, run

```sh
f=A211384Track22FiniteRoof
lean --root="$src" -o "$f.olean" "$src/$f.lean"
```

### Quotients at the opposite prime and its predecessor

Assume a Peak with z ≥ 26 composite, p odd or z odd, and a
passing proposal satisfying the one-sided inequality. Then

    Q_p(q) < Q_p(z).

By [SpanPrime](A211384Track22SpanPrime.lean), take the strict
deletion at qx from LevelStrict, then strip x. If q ≥ 3 and
Q_p(z) < a(q)+a(p), then every x > 1 with q−1 = dx and
(p odd or d odd) also satisfies Q_p(x) < Q_p(z). Indeed the step
at q is one, whereas a(pq)−a(p(q−1)) ≥ a(p). If Q_p(q−1) ≥ Q_p(z)
then Q_p(z) ≥ a(q)+a(p). See
[SpanPrimeBack](A211384Track22SpanPrimeBack.lean).

In particular if pz ≤ q, then q ≠ dz+1 and, when p < z,
q ≠ d(z−1)+1 for every d of the indicated parity.
[FinitePrimeRows](A211384Track22FinitePrimeRows.lean) gives
an earlier unit step in either progression under the one-sided
condition at a(z−1)+2. The hypotheses on z and parity still apply.

### Eliminating least primes congruent to one modulo three

The selected binary jumps can now be required to have a common
least prime **p ≥ 83 with p ≡ 2 modulo 3**. See
[FiniteJunction](A211384Track22FiniteJunction.lean).

For the excluded residue class let J(x) = Q₃(⌈x/3⌉) and
F(x) = Q₂(⌈x/2⌉). For 1000 ≤ x, 6x ≤ y, 2y < n and both
doubling quotients at most b, Prior n gives

    J(x) F(x) ≤ b² J(y).

Use [OffsetLJunctionTransfer](A211384Track22OffsetLJunctionTransfer.lean).
For a shorter gap among the large deletions d = A/r in y = pA,
the two interior primes from FiniteSixty must be the deleted
primes. [OffsetLJunctionPair](A211384Track22OffsetLJunctionPair.lean)
estimates both quotients together. The exponent bound is
2(j+1)+(k+1) ≤ 2m, with m = ⌊log₂ p⌋, p ≤ 4·3^j and p ≤ 6·5^k.
[FourBoundOneJunction](A211384Track22FourBoundOneJunction.lean)
handles the exceptional ranges 109 through 127 and 973 through
1023 by using the two intervening low indices.

After FiniteRoof and the core modules, run

```sh
for suffix in OffsetLJunctionSlot OffsetLJunctionSwap OffsetLJunctionTransfer OffsetLJunctionPush OffsetLJunctionTrial OffsetLJunctionBill OffsetLJunctionColor OffsetLJunctionRun OffsetLJunctionTail OffsetLJunctionPair OffsetLJunctionMeet OffsetLJunctionLead OffsetLJunctionChain OffsetLJunctionBound OffsetLJunctionStep FiniteJunction FinitePrimeRows
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Uniform growth before the first decrease

[FiniteDoubling](A211384Track22FiniteDoubling.lean) discharges
RemainingPrimes. For every b there is a w such that

    Prior n, 2x < n, w ≤ x and u ≥ 2 imply Q_u(x) > b.

The same w works for all u. In particular, for each k the products
p q z of peaks with z ≤ k are bounded. These are existence results.
They give no explicit search cutoff and make no claim about indices
after a first decrease.

To finish the last residue class, choose j with 4·3^j < p ≤ 4·3^(j+1)
and write J(x) = Q₃(⌈x/3⌉). Under the hypotheses of
[OffsetLJunctionTwoRun](A211384Track22OffsetLJunctionTwoRun.lean),
successive large deletions d of A in pA give

    J(pd)^(j+2) Q_p(d) ≤ b^(4(j+2)) J(y)^(j+2),

where y is the next scaled deletion, or A at the last step.
[JointFixedColorEnd](A211384Track22JointFixedColorEnd.lean)
supplies the last sixfold spacing. The intermediate powers cancel.
[JointFixedColorPack](A211384Track22JointFixedColorPack.lean)
bounds J(A)^(j+2) by b³ Q_p(A), using the five initial tripling
intervals together for j ≥ 3.

The strict boundary matters. For Prior (2x) and Q₂(x) ≤ b, every
fixed c and sufficiently large x force a(x) = M(x) > c a(x−1)
and at least three distinct prime factors of x. See
[FiniteEndGrowth](A211384Track22FiniteEndGrowth.lean) and
[FiniteEndpointPair](A211384Track22FiniteEndpointPair.lean).
In the two-prime case write x = p q u with p < q and p ≤ u.
The equality a(x)a(u) = a(pu)a(qu) gives EndCost. For q ≥ 120,
[EndEither](A211384Track22EndEither.lean) produces d with
max(q,u) ≤ 2d < 2x and Q₂(d) ≤ b². The strict result bounds d,
hence both q and u. The bounded-q estimate covers the rest.

### A failed composite proposal from a large quotient drop

Let U = Q_p(z), R = Q_p(qz), and B = a(z−1)+2. At a Peak with
z ≥ 26, U > 2R and the one-sided condition at B, a passing test requires

    4 (U−R) B < R a(z).

Indeed, with m the greedy multiplier at pqz and j the number of
available multiples, [StepLossPrice](A211384Track22StepLossPrice.lean)
gives mU ≤ (j+1)R. The case m = j = 1 is impossible. StepJump then
gives 4jB < m a(z), yielding the displayed bound since m ≥ 1.

For composite z, [FiniteLossPrice](A211384Track22FiniteLossPrice.lean)
proves that reversing this strict inequality gives a failed proposal
at i = z, d = 1 and an earlier composite unit step. In particular,
for fixed b,c and sufficiently large peak product, R ≤ b and
a(z) ≤ cB suffice under the same one-sided and composite hypotheses.
The argument still leaves smaller relative drops, larger jumps and
the existence of a suitable one-sided bound open.

After FinitePrimeRows and the core modules, run

```sh
for suffix in JointFixedColorEnd JointFixedColorPack OffsetLJunctionTwoRun OffsetLJunctionTwoBound OffsetLJunctionTwoStep FiniteDoubling FiniteEndGrowth FiniteEndpointPair FiniteLossPrice
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Testing a large drop without a bound on the greedy jump

Write U = Q_p(z), R = Q_p(qz), X = a(z), Y = a(z−1). At a Peak
with z ≥ 26 suppose the one-sided condition holds at Y+2 and
the proposal passes there. For any positive k with kX ≤ RY,
[InterpWindow](A211384Track22InterpWindow.lean) proves

    U ≤ 2R    or    4k(U−R) < R² and (kU² < 2R³ or k(z−4)U < 4R²).

For p ≥ 3 we can always take k = 1, and for p ≥ 5 we can take
k = Q₂(⌈z/3⌉). Indeed, compare a(z)a(qz) with a(uvd)a(d) using
the prior inequality. Choose (u,v,d) = (2,2q+1,⌈z/2⌉) or
(3,3q,⌈z/3⌉) respectively. In either case uvd < pqz and
X ≤ R a(d). In the second case 2d < z gives the extra factor.
For the cubic estimate use mU ≤ (j+1)R and 2jv(Y+2) < mX from
StepBranch, which imply kvU < R². Either j+1 ≤ 2v or z−4 ≤ 4v.

For p = 2, choose a Peak with largest base at this product. If z
has at most two distinct prime factors then X ≤ UY and

    U ≤ 2R    or    2 < R and (U < 2R² or z−4 < 4R).

For even z the stronger bound X ≤ RY holds. See
[InterpPair](A211384Track22InterpPair.lean) and
[InterpTinyStrong](A211384Track22InterpTinyStrong.lean).
For z = rsx with exactly two distinct prime factors r < s, x > 1,
[InterpSplit](A211384Track22InterpSplit.lean) also gives X ≤ RY
when r ≥ 19 and q ≤ s. This last estimate only needs the resets
at z,qz in addition to the Peak and factorization hypotheses.

For composite z, [FiniteInterp](A211384Track22FiniteInterp.lean)
turns violation of the necessary quotient conditions on either
side at a largest base into a failed test and an earlier composite
unit step. The p ≥ 3 test works without the largest-base assumption.

### Two deletions of a base with any number of prime factors

Let p = 2, z = rsx with r < s prime, x > 0. Suppose that
r ≤ qx and either r ≥ 3 or s ≥ 13. Assume the one-sided condition
and a passing test at the same positive argument, with z ≥ 24.
Put G₀ = G(r,s,qx), H₀ = H(r,s,qx), and let m be the greedy multiplier.
[InterpSideRatio](A211384Track22InterpSideRatio.lean) and
[FiniteEndThirdPrice](A211384Track22FiniteEndThirdPrice.lean) give

    G₀² U < H₀² R²,    H₀ divides D = ∏_{d|x, d<x} m(rsd)m(qrsd).

For the first bound put w = qx. The prior inequalities give an
index d with Q_r(w)²a(d) ≤ a(qz−1) and a(sw)² ≤ a(2qz)a(d).
Multiplying and cancelling gives G₀²a(qz) ≤ H₀²R a(qz−1).
Now use U a(qz−1) < R a(qz). For the divisibility, successively
delete the other primes from the modulus. The two resets remove
the factors at d = x. Thus D²R² ≤ G₀²U suffices for descent at
a qualifying proposal. When x is prime, D = m(rs)m(qrs).
See [FiniteInterpPrice](A211384Track22FiniteInterpPrice.lean).

Another test uses Q₂(qz−1). For all positive w and r < s prime,
[FiniteEndThirdAll](A211384Track22FiniteEndThirdAll.lean) shows
that EndCost(r,s,w,b) implies Q₂(rsw−1) ≤ b Q₂(w) under Prior(2rsw).
Its contrapositive gives the local relative growth test at w = qx.
It also extends the uniform exclusion of bounded EndCost to all
positive cofactors.

When z = rstx has just the three prime factors r,s,t, the two
resets at z,qz give pairwise coprime factors H(r,s,tqx),
H(r,t,sqx), H(s,t,rqx). Their product divides the lcm of the
corresponding H values at qx. With w = qx, this also gives

    a(rstw)a(rw)a(sw)a(tw) ∣ gcd(Q_r(w),Q_s(w),Q_t(w)) a(w)a(rsw)a(rtw)a(stw).

See [FiniteEndThirdTriple](A211384Track22FiniteEndThirdTriple.lean)
and [FiniteEndThirdDifference](A211384Track22FiniteEndThirdDifference.lean).
The bounds allow simultaneous jumps for which the indicated
inequalities all hold. The one-sided condition also remains open.

### Short intervals at a doubled prime power

Suppose Prior n and 2r^(j+2) < n, with r prime. If the term there
more than doubles, [InterpShiftInduct](A211384Track22InterpShiftInduct.lean)
gives a composite i with greedy multiplier at most four times the
length of its interval when r ≥ 11. The intervals are

    (r^(j+1), (r^(j+2)−2^(j+2))/(r−2)] and (r^(j+2)−2^(j+2), r^(j+2)).

Here length counts integers. For j = 0, r ≥ 41 is necessary
by [InterpShiftRange](A211384Track22InterpShiftRange.lean), and
some i in {r+1,r+2,r²−3,r²−2,r²−1} has 8a(i−1) < 7a(i) and
multiplier at most seven by [InterpShiftWitness](A211384Track22InterpShiftWitness.lean).

After FiniteLossPrice and the core modules, run

```sh
for suffix in FiniteEndThirdRoom FiniteEndThirdAll FiniteEndThird FiniteEndThirdSplit FiniteEndThirdCharge FiniteEndThirdFace FiniteEndThirdCover FiniteEndThirdInherit FiniteEndThirdLedger FiniteEndThirdProduct FiniteEndThirdPairs FiniteEndThirdPrice FiniteEndThirdTriple FiniteEndThirdDifference FiniteInterp FiniteInterpPrice
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact halves and fourfold jumps

Let (2,q,z) be a Peak, z ≥ 26, Y = a(z−1), U = Q₂(z), R = Q₂(qz).
Assume the one-sided condition and a passing test at Y+2.
[HalvingBinary](A211384Track22HalvingBinary.lean) gives

    max(Q_q(z),2Q_q(2z)) < Q_q(z−1).

There is no comparison hypothesis between q and z. Prior gives
a(2q) ≤ Q_q(z) by interpolating from a multiple of 9 and using
the explicit tripling bound. The previous row inequality then
gives the strict drop. If Q₂(z−1) ≤ U, equality holds there,
U = 2R, the multiplier at 2qz is one, and

    U (a(⌊q/2⌋) + ⌊q/2⌋) < a(2q),    U < Q₂(q) Q₂(⌊q/2⌋).

See [InterpPackBound](A211384Track22InterpPackBound.lean). The
interval [q(z−1),qz−1] contains two multiples of ⌊q/2⌋.

For any such Peak with 2G ≤ Y, [HalvingJump](A211384Track22HalvingJump.lean)
gives a second alternative. Either U = 2R and the multiplier m at
2qz equals one, or both rounded sides are at least their second
multiples and, with j = slots(2,q,z),

    4(Y+2) < a(z),    4j(Y+2) < m a(z).

Indeed, when G < 2T, each preceding quotient exceeds its current
value by at least the current value divided by G. This suffices
for both rounded sides by [HalvingGrid](A211384Track22HalvingGrid.lean).

For a largest-base Peak with at most two distinct prime factors
in z, we now have **6U ≤ Y and a(z) ≤ RY**. Write z = rsx with
r < s prime, x > 1. The resets give

    a(2z)a(2x) = a(2rx)a(2sx) ≤ Y a(z).

For odd r, [InterpOddStrong](A211384Track22InterpOddStrong.lean)
bounds the jump using the exact quotient identities at x and qx,
with separate estimates for nearby and separated primes. For
r = 2 use InterpTinyStrong. This proves the two bounds and
removes the restrictions on the odd case of the cubic estimate.
[FiniteHalving](A211384Track22FiniteHalving.lean) gives an earlier
composite unit step if any of these necessary conditions fails.
A jump with 2Y < a(z) ≤ 4(Y+2) now requires *both* quotients
to halve. Neither the half nor the larger jumps are excluded.

### Explicit lower bounds and short intervals

Under Prior n, Q₂(x) ≥ 12 for x ≥ 29 and 2x < n, and Q₃(x) ≥ 29
for x ≥ 24 and 3x < n. See [InterpShiftTwelve](A211384Track22InterpShiftTwelve.lean)
and [InterpShiftTwentyNine](A211384Track22InterpShiftTwentyNine.lean).
For a prime r with 2r² < n and a jump above double at 2r², we get
r ≥ 59, Q₂(r) ≥ 24 and 7a(2r) ≤ 8a(2r−1). At least one pair (i,b)
in the following list has i divisible by at least three primes
counted with multiplicity, at least two distinct, multiplier at most b,
and (b+1)a(i−1) < b a(i).

    (r²−3,4), (r²−2,20), (r²−1,100), (2r−3,20), (2r−2,11), (2r−1,7).

See [InterpShiftFinal](A211384Track22InterpShiftFinal.lean).
For any fixed b the same factor count holds at every sufficiently
large i < n with multiplier at most b, by uniform doubling growth.
FiniteHalving also gives a two-interval alternative for large r.

For a largest-base Peak (2,q,6t) with q > 3 and t prime, jumps
above double at the base and both sides force
gcd(a(4t),a(3t)) = a(t), 2 ∣ a(t), 8 ∤ a(t) and t ≡ 11 modulo 12.
See [FiniteEndThirdCommon](A211384Track22FiniteEndThirdCommon.lean).
Other small primes and interval tests appear in
[FiniteEndThirdTiny](A211384Track22FiniteEndThirdTiny.lean)
and [FiniteEndThirdInterval](A211384Track22FiniteEndThirdInterval.lean).

After FiniteInterpPrice and the core modules, run

```sh
for suffix in FiniteEndThirdShort FiniteEndThirdInterval FiniteEndThirdRepeat FiniteEndThirdTiny FiniteEndThirdCommon FiniteHalving
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Rounding at both sides and three-prime bases

Take a Peak (2,q,z), z ≥ 26. Write Y = a(z−1), U = Q₂(z), R = Q₂(qz).
Assume the one-sided condition at Y+2. Each necessary condition
below for passing the test gives a descent criterion by contraposition
when z is composite.

* If the test passes, z ≥ 96 and U ≥ 37. If q ≤ 23, also U < Q₂(z−1).
  [InterpPackThirtySeven](A211384Track22InterpPackThirtySeven.lean)
  uses a lower bound Q₂(i) ≥ 37 for 96 ≤ i and 2i below the first
  decrease. The prefix certificate through index 2868 uses the recurrence
  with complementary divisor pairs and checks for overflow.
* Suppose there are at most k distinct prime factors of z other than q,
  all larger than q^k. Under the resets, the product of Q_q(d) over
  the corresponding deletions d = z/r bounds Q_q(z). For the deletions
  in increasing order, shift each interval [d,qd] by the successive
  multipliers 1,q,q²,… . Prior increases the quotients, the intervals
  have disjoint interiors, and the last ends before z.
  This gives 3Q_q(z) ≤ Y. If q ≤ 23 or Q₂(q)Q₂(⌊q/2⌋) ≤ U then both
  previous quotients are strictly larger than the current ones.
  [GridFourth](A211384Track22GridFourth.lean) gives

      4(Y+2) < a(z),    4 slots(2,q,z)(Y+2) < multiplier(2qz) a(z).

  This also holds when U = 2R. For any fixed upper bound on q, uniform
  growth supplies the second comparison for all sufficiently large z.
  See [FiniteGridUniform](A211384Track22FiniteGridUniform.lean) for the
  resulting earlier composite when a(z) ≤ 4(Y+2).
* [GridRoom](A211384Track22GridRoom.lean) uses odd multipliers
  1,3,7,15,… for the doubling quotients. For at most k distinct odd
  prime factors, all larger than 2(2^k−1), it gives 3U ≤ Y and the
  exact-half or fourfold alternative.
* For z = rstx, r < s < t prime, with no other prime factors, we obtain
  6U ≤ Y and the same alternative if x = 1 or the set of primes differs
  from both {2,3,5} and {3,5,7}. In the latter case U a(2sx) ≤ Y.
  The proof cancels common factors in the product of three shifted
  terms and uses two earlier quotient comparisons. The squarefree case
  uses a separate estimate on the product of deletion quotients.
  See [FiniteGridJump](A211384Track22FiniteGridJump.lean).
* For fixed r,s,q,x with 100 ≤ r < s, every fixed multiple of a(rstx)
  is at most RY for sufficiently large t under the same three-prime
  support and passing conditions. The pointwise comparison is in
  [InterpExtraTriple](A211384Track22InterpExtraTriple.lean).

These tests leave open the possibility of a larger jump and the
existence of a suitable one-sided bound.

After FiniteHalving and the core modules, run

```sh
for suffix in FiniteEndThirdLast FiniteEndThirdThree FiniteEndThirdBinary FiniteEndThirdRows FiniteEndThirdClose FiniteEndThirdFifteen FiniteEndThirdSquarefree FiniteGridTriple FiniteGridJump FiniteGridUniform
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### An explicit test on the prefix and the last interval

At a Peak (2,q,z) with z ≥ 26, put U = Q₂(z), Y = a(z−1).
Assume the one-sided condition and that the test passes at Y+2.
For **every** i with 1 < i ≤ q/2,

    2 Q₂(i) Y < a(2z).

Indeed an odd multiple of i lies in [q(z−1),qz). Prior increases
the doubling quotient at this multiple, and the strict drop in
Q_q at z bounds that quotient from above. See
[InterpPackPrefix](A211384Track22InterpPackPrefix.lean).
[FinitePackDescent](A211384Track22FinitePackDescent.lean) gives an
earlier composite on failure of this bound, and a computable upper
bound packProduct(z) on pqz at a passing Peak with p ≤ q.

If a(z) ≤ 4(Y+2), the increment at 2z−1 is at most 2Q₂(z−1),
with equality possible only when q > 23. This requires no restriction
on the factors of z. See [InterpPackLarge](A211384Track22InterpPackLarge.lean).
For q ≥ 29 and Q₂(z−1) = U, we have

    11 a(2q) < (Q_q(z−1)−Q_q(z)) Y.

In this case Q₂ is nondecreasing on [q(z−1),qz) whenever
a(z) ≤ 24 U Y². See [InterpPackCharge](A211384Track22InterpPackCharge.lean)
and [InterpPackOrdered](A211384Track22InterpPackOrdered.lean).

### Three odd factors, with or without a power of two

Write z = rstx with 3 ≤ r < s < t prime and no other odd prime
factors. Under Prior n with z < n and a(2z) = M(2z),
[GridLaneSupport](A211384Track22GridLaneSupport.lean) gives

    Q₂(z) a(rsx) ≤ a(z−1)

unless (r,s) = (3,5) or the triple is one of

    (3,7,11), (3,7,13), (3,11,13), (3,11,17), (3,11,19),
    (3,13,17), (3,13,23), (3,17,29), (7,11,13).

The proof permutes the three deletions before applying the odd
multipliers to the doubling intervals.

When r = 3 and s = 5, put b = Q₂(15x). If a(z−1) < 2Q₂(z), then

    a(3tx) a(5tx) < 2b a(6tx).

Suppose (648(b+1))³ ≤ 5tx and 12b ≤ Q₂(⌊5tx/2⌋). Some d in
(5tx,6tx] then has **at least four distinct prime factors** and
a(3tx)a(5tx) < b d M(d). The second condition is eventually automatic
for fixed x by uniform quotient growth. See
[FiniteLaneFour](A211384Track22FiniteLaneFour.lean) and
[FiniteLaneUniform](A211384Track22FiniteLaneUniform.lean).
The earlier large modulus need not give a unit step.

For z = 30x or 105x with exactly the three indicated primes and
x ≥ 3, [FiniteEndSmallFour](A211384Track22FiniteEndSmallFour.lean)
uses a sharper unweighted argument. Failure of 2Q₂(z) ≤ a(z−1)
under the same doubled reset, with a(z) > 2a(z−1) in the second
case, requires an earlier d ≥ 2869 with at least four distinct
prime factors in (10x,12x] or (14x,15x], respectively.

Finally, for a passing Peak as above, z = rstx with only the three
distinct primes r,s,t, 5 ≤ r < s and (r,s) outside {(5,7),(5,13)},
every fixed k satisfies k a(z) ≤ Q₂(qz) Y for sufficiently large z
at fixed r,s,x, uniformly in q and t. Apply
[interp_extra_general_fixed](A211384Track22InterpExtraGeneralUniform.lean)
to binary_peak_bound. The larger jumps that meet the estimates
and the general one-sided hypothesis remain open.

After FiniteGridUniform and the core modules, run

```sh
for suffix in FiniteEndSmallCost FiniteEndSmallRise FiniteEndSmallModulus FiniteEndSmallTwo FiniteEndSmallThree FiniteEndSmallCube FiniteEndSmallFit FiniteEndSmallLow FiniteEndSmallHigh FiniteEndSmallTable FiniteEndSmallPay FiniteEndSmallWide FiniteEndSmallFirst FiniteEndSmallMiddle FiniteEndSmallLast FiniteEndSmallFour FinitePackBox FinitePackPrice FinitePackDescent FiniteLaneCube FiniteLaneLow FiniteLaneExact FiniteLaneFour FiniteLaneUniform
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Passing the cost of a large modulus to four odd primes

Assume Prior n. For any fixed natural B and k and all sufficiently
large d, suppose

    d ≤ 2u,   5d ≤ 6v,   v < n,   a(u) a(v) < B d^k M(d).

Then some j in [d/6,d] has **at least four distinct odd prime factors**.
There are u',v' with j ≤ 2u', 5j ≤ 6v', v' < n and

    a(u') a(v') < B d^k j M(j).

[FiniteRatioObstruction](A211384Track22FiniteRatioObstruction.lean)
gives a pointwise version as well. The lower bound on d is uniform
in n,u,v. The proof has three steps.

1. [FiniteRatioPower](A211384Track22FiniteRatioPower.lean) iterates
   the lower bound on doubling quotients. Given B and k, for all
   sufficiently large ratios u/y with 0 < y and u < n,
   B u^k a(y) ≤ y^k a(u). This pays for any fixed polynomial in d when
   the ratio is at least half the cube root of d.
2. The deletion bounds for at most three primes and the shifted
   intervals for even indices leave just one possible support without
   four odd primes, namely d = 210x with no other prime factors.
   Write b = B d^k. The two bounds in
   [FiniteRatioSpan](A211384Track22FiniteRatioSpan.lean) and
   [FiniteRatioDouble](A211384Track22FiniteRatioDouble.lean) give

       a(21x) a(35x) < b a(42x),    a(21x) a(15x) < b a(30x).

3. The first inequality gives j in (35x,42x] with
   a(21x) a(35x) < b j M(j). If j = 210y has the same support,
   [FiniteRatioOnce](A211384Track22FiniteRatioOnce.lean) combines the
   second inequality with the deletion bound at j to give
   a(21y) a(35y) < b² j. This contradicts the growth estimate since
   d ≤ 6j. Thus the exceptional support cannot occur twice in this step.

If an obstruction has exactly four distinct prime factors, all odd,
write them p < r < s < t. At sufficiently large indices with any
fixed polynomial weight, [FiniteSpanFar](A211384Track22FiniteSpanFar.lean)
forces t < pr. For p = 3,
[FiniteTernaryFour](A211384Track22FiniteTernaryFour.lean) leaves
only (r,s,t) in {(5,7,11), (5,7,13), (5,11,13), (7,11,13)}.
These results do not rule out the remaining supports or produce a
unit step at the smaller index.

### Bounds on the final doubling quotient

At a passing Peak (2,q,z) with z ≥ 26, assume the one-sided condition
at Y+2, where Y = a(z−1). Put X = a(z), U = Q₂(z), R = Q₂(qz),
m = multiplier(2qz). If 2G ≤ Y then

    m U² Y < 2 R² X.

For k > 0, kX ≤ RY therefore implies k m U² < 2 R³.
See [InterpExtraThreshold](A211384Track22InterpExtraThreshold.lean).
For z = 3stx with only those three primes, s in {19,29,37} or s ≥ 47,
and s,x fixed, [InterpExtraThirdUniform](A211384Track22InterpExtraThirdUniform.lean)
gives kX ≤ RY for sufficiently large z using binary_peak_bound.

For q > z, put C = ⌊(a(2z)−1)/(2Y)⌋. For each prime divisor r of z
let h(r) be the least nonnegative integer h with z−1 ≤ 2^h(r−1).
Writing H for the sum of h(r) over the distinct prime divisors,
[FinitePackPower](A211384Track22FinitePackPower.lean) gives Q_z(q) ≤ C^H.
If Q₂(z−1) ≤ U and either z is odd or Q₂(q) < U, then a(q) < U C^H
by [FiniteTieOdd](A211384Track22FiniteTieOdd.lean).

After FiniteLaneUniform and the core modules, run

```sh
for suffix in FiniteEndSmallStart FiniteEndSmallSpan FiniteEndSmallInitial FiniteSpanFifteen FiniteSpanSplit FiniteSpanEven FiniteSpanLast FiniteSpanDelete FinitePackChain FinitePackFactors FinitePackPower FiniteTieOdd FiniteRatioPower FiniteRatioCube FiniteRatioTwo FiniteRatioThree FiniteRatioFour FiniteRatioStart FiniteRatioOdd FiniteRatioSpan FiniteRatioDouble FiniteRatioOnce FiniteRatioObstruction FiniteTernaryLane FiniteSpanBridge FiniteSpanPay FiniteSpanFar FiniteTernaryFour
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A smaller modulus from four odd primes starting at three

Under Prior n, let d have exactly four distinct prime factors, all odd,
with least factor 3. Suppose d ≤ 2u, 5d ≤ 6v, v < n, and

    a(u) a(v) < B d^k M(d).

For any fixed B,k and all sufficiently large d there is j with at least
four distinct prime factors and

    d/900 ≤ j ≤ d/13,   a(u') a(v') < B² d^(2k+3) M(j),

for some u',v' < n. The two endpoint bounds are either
j ≤ 3u' and 5j ≤ 6v', or j ≤ 2u' and 7j ≤ 10v'.
See [FiniteTernaryDescent](A211384Track22FiniteTernaryDescent.lean).

* For d = 3003x with no additional prime factors, the two product
  comparisons at 91x and 116x give M(d) a(77x) ≤ a(u) a(v).
* For d = 2145x, write b = B d^k. The paired quotient estimate yields
  a(55x) a(65x) a(143x) < b² a(147x). The recurrence supplies a large
  modulus in (65x,74x] or (143x,147x].
* For d = 1155x or 1365x, the recurrence gives a large modulus in
  (77x,83x] or (91x,98x], respectively. The first endpoint is 35x,
  so it may be less than half the new index.
* [FiniteThirdDown](A211384Track22FiniteThirdDown.lean) handles the
  weaker bounds. At the one-third endpoint only {2,3,5} and {2,5,7}
  can obstruct the estimate among supports with at most three primes.
  At seven tenths only {2,3,5} can obstruct it. A step from 70y leads
  to (7y,10y] with the seven-tenths bound. A step from 30y leads to
  (5y,6y] with the original endpoint bounds.

For d with exactly four odd prime factors p < r < s < t and no others,
p ≥ 5, the original obstruction requires t < 7p and, if r ≥ 11,
t < 6p for all sufficiently large d. See
[FiniteSpanSix](A211384Track22FiniteSpanSix.lean).

The smaller modulus can have different prime factors and weaker endpoint
bounds. It is not known to give an earlier unit step.

### Even bases in the quotient equality case

For a widest passing Peak (2,q,z) with z ≥ 26 and the one-sided bound at
Y+2, even z with at most two distinct prime divisors requires 4q ≤ z.
In particular, for a composite base z < q with Q₂(z−1) ≤ U and
U C^H ≤ a(q), passing requires even z, at least three distinct prime
divisors of z, Q₂(q) ≥ U, and U not a prime power.
[FiniteTieDescent](A211384Track22FiniteTieDescent.lean) gives a failed
test and an earlier unit step if any of these necessary conditions fails.

After FiniteTernaryFour and the core modules, run

```sh
for suffix in FiniteTieDescent FiniteSpanThird FiniteSpanFit FiniteSpanClose FiniteSpanSix FiniteTernarySeven FiniteTernaryPair FiniteTernarySplit FiniteTernaryTail FiniteThirdPay FiniteThirdSmall FiniteThirdEven FiniteThirdOdd FiniteThirdOutcome FiniteTenthsHigh FiniteTenthsLow FiniteTenthsOdd FiniteTenthsOutcome FiniteTenthsSteps FiniteThirdRange FiniteThirdDown FiniteTernaryWindow FiniteTernaryDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Large slot counts force four distinct prime factors

Take a Peak (p,q,z), z ≥ 26. Assume the one-sided condition at Y+2 and
suppose the proposal passes there. Put X = a(z), Y = a(z−1), U = Q_p(z),
R = Q_p(qz), m = multiplier(pqz), j = slots(p,q,z).

* If 2(j+1) ≤ Y, then m U² Y < 2 R² X. For any positive k with kX ≤ RY
  this gives k m U² < 2 R³. This holds for all prime pairs, even if
  2G > Y. See [OriginCubic](A211384Track22OriginCubic.lean).
* Otherwise Y² < 4X and U Y² < 5 R X, hence k U Y < 5 R².
  [OriginSplit](A211384Track22OriginSplit.lean) uses the count with
  ⌊Y/2⌋ in place of j+1. The reset at z forces z ≥ 2869 with at least
  four distinct prime factors. If z lacks four odd prime factors,
  z = 210x with x ≥ 14, no additional primes, and an earlier modulus
  at i in (35x,42x] with i ≥ 2869, at least four odd prime factors
  and a(21x) a(35x) < i M(i).
* For p = 2 this last exception is impossible. Multiply the deletion
  bounds at z and 2z and cancel the three intermediate terms. The
  prior comparison at 30x gives a(60x) a(84x) ≤ a(180x) a(30x), so

      a(2z) a(21x) a(15x) ≤ Y³ < 8 a(2z).

  Thus if z is composite with fewer than four distinct odd prime
  factors, the one-sided condition and 2(j+1) > Y imply a failed
  proposal and an earlier unit step. See
  [FiniteLaneOdd](A211384Track22FiniteLaneOdd.lean).

For sufficiently large d, the smaller-modulus result for four odd
primes with polynomial weight now covers least primes 3, 5 and 7
with the same constants. See [FiniteSpanDown](A211384Track22FiniteSpanDown.lean).
For sufficiently large z at a widest passing Peak (2,q,z), the
exact-half or fourfold alternative holds unless z has four distinct
prime factors or there is a modulus at d in [z/8,z/2) with
a(u) a(v) < d M(d), d ≤ 2u, 5d ≤ 6v and v < 2qz. In the latter
case there is also a modulus at i in [d/6,d] with four odd prime
factors and weight d i, as in
[FiniteLaneBinary](A211384Track22FiniteLaneBinary.lean).

### The predecessor quotients and prime squares

At a passing Peak (2,q,z) with z ≥ 26 and the one-sided condition,
suppose Q₂(z−1) ≤ U, q > z and U C^H ≤ a(q) with C,H as in
FinitePackPower. Then D = Q_z(q−1) − Q_{z−1}(q) is positive,
U D ≤ Q₂(q), and 2D Y < X. If X ≤ 4Y or Q₂(q) < 2U, D = 1 and
Q_d(q−1), Q_k(q) are coprime for every d dividing z and k dividing z−1.
See [FiniteTiePrice](A211384Track22FiniteTiePrice.lean).

Suppose p is prime with a unit step at p², Prior (p²) holds and
p+1 = 2q. For fixed d,s,t ≥ 1 and all sufficiently large p, if

    a(p²) v = u a(p)^m,    1 ≤ m ≤ d,    u,v > 0,

then max(u,v,a(q)−a(q−1)) > max(Q_s(x),Q₂(q−1))^t for every
1 < x ≤ p. In particular for q prime, a(p²) = a(p)^m forces m > d.
[FiniteSquareRatio](A211384Track22FiniteSquareRatio.lean) combines
a congruence modulo a(q) with the uniform quotient growth estimate in
[FiniteSquareGain](A211384Track22FiniteSquareGain.lean).

These criteria leave the general descent open.

After FiniteTernaryDescent and the core modules, run

```sh
for suffix in FiniteSquareGain FiniteLaneShape FiniteLaneControl FiniteLaneTriple FiniteLaneBinary FiniteLanePoint FiniteLaneHigh FiniteLaneCancel FiniteLaneEighth FiniteLaneOdd FiniteSpanRectangle FiniteSpanLayout FiniteSpanLane FiniteSpanSection FiniteSpanPlan FiniteSpanSmall FiniteSpanSeven FiniteSpanTenths FiniteSpanTen FiniteSpanCorners FiniteSpanLocal FiniteSpanDown FiniteTiePrice FiniteSquareRatio
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Four odd primes at a large slot count

Suppose Prior n and d ≤ n. For d = prstx with exactly four prime
divisors, all odd, p < r < s < t, x positive, we have

    a(rsx) M(d) ≤ a(d−1)².

See [FiniteSpanHigh](A211384Track22FiniteSpanHigh.lean). For exactly
five odd primes p < r < s < t < u, no other primes and d = prstux,
the corresponding bound a(rstx) M(d) ≤ a(d−1)² holds if u ≥ pt or
u ≥ 14p², by [FiniteSpanOuterSquare](A211384Track22FiniteSpanOuterSquare.lean).

Take a Peak (2,q,z) with z ≥ 26, the one-sided bound at a(z−1)+2
and 2(slots(2,q,z)+1) > a(z−1). If the test passes, then either z
has at least five distinct odd prime factors or all of the following
hold.

* z = 210ty with t in {11,13,17,19}, y ≥ 6 and no prime factors
  besides 2,3,5,7,t.
* a(21ty) a(15ty) a(105y) < 8 a(420y).
* There is d in (231y,420y] with at least four distinct prime factors
  and a(231y) a(165y) a(105y) < 8 d M(d).

The first claim follows from multiplying the deletion bounds at z,2z
and cancelling the intermediate terms. The remaining comparisons use
the strict inequality a(z−1)³ < 8 a(2z).
[FiniteFourPeak](A211384Track22FiniteFourPeak.lean) classifies the
possible supports. [FiniteFourCost](A211384Track22FiniteFourCost.lean)
gives the second claim. The prior doubling bound Q₂ ≥ 37 from index 96
onward pays for the last deletion in
[FiniteCornerWeight](A211384Track22FiniteCornerWeight.lean).
[FiniteCornerDescent](A211384Track22FiniteCornerDescent.lean) gives a
failed test and an earlier unit step for composite z when both branches
are excluded. The large earlier modulus alone does not imply a unit step.

For a passing Peak (p,q,z) with z ≥ 26 and the same one-sided and
large-slot assumptions, take the k deletions
d = z/r by distinct primes r other than p. If all d ≥ 3 and pd ≤ cz
for an odd positive c, then p ≤ 2(9c)^k. If pd < z for each deletion,
then p ≤ 2·3^k and some such r is at most (2·3^k)^k + 2·2^k.
See [FiniteSpanRisePeak](A211384Track22FiniteSpanRisePeak.lean).

### Explicit exponent tests and a drop at a power of two

For prime p with Prior (p²), a unit step at p² and a(p²) = a(p)^m,

* If p ≥ 193 and (p+1)/2 is prime then p < 2^(m²).
  See [FiniteSquareExplicit](A211384Track22FiniteSquareExplicit.lean).
* If b ≥ 2, k ≥ 96, t = (b+1)k+1 and bk+1 are prime and p = 2bt+1,
  then p ≤ 2(4b+5)^((1+2m)(m−1)).
  See [FiniteSquareGrid](A211384Track22FiniteSquareGrid.lean).

Under the hypotheses on the predecessor quotients in FiniteTiePrice
at a widest Peak, write z = d·2^k with d odd. Then d > 1 and
Q₂(2^k q) < Q₂(z) ≤ Q₂(q). Hence Q₂(2^(j+1)q) < Q₂(2^j q) for some
j < k. These successive doublings are excluded from the definition of
Prior, so this decrease alone gives no contradiction.
See [FiniteTieScale](A211384Track22FiniteTieScale.lean).

After FiniteSquareRatio and the core modules, run

```sh
for suffix in FiniteSpanCover FiniteSpanTwo FiniteSpanEdge FiniteSpanWide FiniteSpanWideSteps FiniteSpanHigh FiniteSpanFifth FiniteFourDel FiniteFourConsec FiniteFourPair FiniteFourThree FiniteFourStrict FiniteFourCorner FiniteFourPeak FiniteFourCost FiniteCornerShort FiniteCornerScale FiniteCornerWeight FiniteCornerTriple FiniteCornerTwo FiniteCornerWindow FiniteCornerDescent FiniteSpanSupportFive FiniteSpanFee FiniteSpanOuter FiniteSpanOuterUniform FiniteSpanOuterSteps FiniteSpanOuterSquare FiniteSpanRise FiniteSpanRiseOne FiniteSpanRiseList FiniteSpanRisePeak FiniteSquareExplicit FiniteSquareGrid FiniteTieScale
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Five distinct primes are necessary in each earlier window

Under the hypotheses of FiniteCornerDescent, the earlier modulus in
(231y,420y] must have **at least five distinct prime factors**. Thus
[FiniteCornerLink](A211384Track22FiniteCornerLink.lean) gives a
failed proposal and an earlier composite unit step if z lacks five
odd prime factors and there is no such five-prime modulus in any of
the four possible windows.

For d = prstx with exactly four prime factors p < r < s < t, counted
without multiplicity, and d ≤ 420y < n, Prior n gives

    8 d M(d) ≤ a(231y) a(165y) a(105y).

Two common factors in the deletion bound pay for 8d. If p ≥ 7, the
three smaller deletion terms are each at most a(pstx). Choose odd
j,k with jk ≥ p, 20jk² ≤ 11pr and 28j²k ≤ 11pr. Three uses of
the earlier quotient comparisons at w = stx, jw, kw give

    a(jkw)³ ≤ a(jk²w) a(j²kw) a(w).

The remaining factor a(w) cancels. Smaller primes use direct comparisons.
See [FiniteCornerCube](A211384Track22FiniteCornerCube.lean) and
[FiniteCornerBound](A211384Track22FiniteCornerBound.lean).

For d with exactly five odd prime factors p < r < s < t < u and no
others, d ≤ n, Prior n and a(d−1)² < 4M(d), the greedy multiplier
at d/u exceeds a(rst)/4, including when u² divides d. See
[FiniteSpanBucketStep](A211384Track22FiniteSpanBucketStep.lean).
For a passing Peak (p,q,z) with the large-slot and one-sided hypotheses
and k deletions by primes other than p, let r ≤ p be the smallest
deleted prime. If each deletion is at least 3 and r > 6·9^k, then
p r^k ≤ 2(27p)^k and some other prime below p divides z, by
[FiniteSpanRisePower](A211384Track22FiniteSpanRisePower.lean).

For a widest passing Peak (2,q,z) with z ≥ 26, the one-sided condition
and q ≥ 4z, put U = Q₂(z). For every z = dx with odd d > 1, some
composite i in (qx−2(z−1),qx] has Q₂(i) < U ≤ Q₂(i−1) and
a(i) < U(a(i)−a(i−1)). The witnesses for different x are distinct.
In the exact-half case with z = t·2^k, t odd, k > 0 and U ≤ Q₂(q),
each proper divisor of t also forces a separate doubling loss. The
latter result needs only q > z. See
[FiniteTieWindow](A211384Track22FiniteTieWindow.lean) and
[FiniteTieRows](A211384Track22FiniteTieRows.lean).

After FiniteTieScale and the core modules, run

```sh
for suffix in FiniteCornerPay FiniteCornerOdd FiniteCornerCube FiniteCornerTripleFit FiniteCornerFitLow FiniteCornerSmall FiniteCornerEven FiniteCornerBound FiniteCornerFive FiniteCornerLink FiniteTieWindow FiniteTieRows FiniteTieRowsDescent FiniteSpanRiseFirst FiniteSpanRisePower FiniteSpanBucket FiniteSpanBucketAll FiniteSpanBucketPower FiniteSpanBucketLast FiniteSpanBucketStep
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A cubic bound and six distinct prime factors

Let (p,q,z) be a Peak, z ≥ 26. Assume the one-sided bound at Y+2
and a passing test there. Write X = a(z), Y = a(z−1), U = Q_p(z),
R = Q_p(qz), m = multiplier(pqz) and j = slots(p,q,z). If 2(j+1) > Y,
[OriginPayment](A211384Track22OriginPayment.lean) and
[OriginCube](A211384Track22OriginCube.lean) give

    j Y² < 4m X,    Y³ < 16m M(z),    m divides R.

For any positive k with k X ≤ R Y this forces k(Y−1)Y < 8m R.
Retaining m also shows that either z has at least six distinct prime
factors or both z < 2m and a(⌊√z⌋) < 16m.

For the latter estimate, the high-slot classification leaves the
four-prime support 2,3,5,7 or at least four odd primes. At exactly
five factors d = prstux, p < r < s < t < u, the deletion estimates give

    a(rsux) a(rstx) M(d) ≤ a(d−1)³.

For p odd this uses the quadratic estimate on the first four
deletions. For p = 2 pair the doubling quotients for r,t and for
s,u. The product of the two remaining indices is at least d.
The four-prime case has a similar pair. See
[FiniteSlotCharge](A211384Track22FiniteSlotCharge.lean).

Hence for any fixed b,k, all sufficiently large z with at most five
distinct prime factors and m ≤ b z^k satisfy 2(j+1) ≤ Y. Uniform
quotient growth enters via the lower bound on a(⌊√z⌋).
[FiniteSlotDescent](A211384Track22FiniteSlotDescent.lean) gives a
failed proposal and an earlier unit step for composite z under the
one-sided hypothesis if either of these holds in that range.

* 2 R² M(z) ≤ m U² Y.
* p ≥ 3 and 2 R³ ≤ weight(p,z) m U².

No upper bound on X/Y is assumed. The first test also holds pointwise
for z ≥ 26 with 2R ≤ z and fewer than six distinct prime factors,
by [FiniteSlotEither](A211384Track22FiniteSlotEither.lean).

At p = 2, still assuming 2(j+1) > Y, odd z needs six distinct primes
regardless of m. At five odd primes, the two resets give a common
multiple of the doubled deletion terms that bounds a(2z), leading
to 8a(2z) ≤ Y³. This contradicts Y³ < 8a(2z). Thus z ≥ 255255 for
odd z and z ≥ 30030 for even z. An even z lacking five distinct
odd primes needs z ≥ 83160 and the earlier modulus in the window
(231y,420y] must have five distinct odd primes. See
[FiniteSpanDoubleSix](A211384Track22FiniteSpanDoubleSix.lean) and
[FiniteSlotMinimum](A211384Track22FiniteSlotMinimum.lean).

### A signed polynomial restriction at prime squares

Let p ≥ 193 be prime, p+1 = 2q. Assume Prior (p²) and a unit step at
p². Write A = a(p²), X = a(p), D = a(q)−a(q−1). When 2^(3r+1) ≤ p,

    X^(3r+1) < D^(3r) A^(r+1).

For prime q, put K = Q₂(q−1). Any signed integer polynomial of
length L with value A/X at X must have sum of absolute coefficients
at least K^m if 2^((L+1+m)L+m+1) ≤ p. See
[FiniteSquareCube](A211384Track22FiniteSquareCube.lean) and
[FiniteSquareWeight](A211384Track22FiniteSquareWeight.lean).

After FiniteSpanBucketStep and the core modules, run

```sh
for suffix in FiniteSquareCube FiniteFiveEven FiniteFivePair FiniteFiveGeneral FiniteFiveAlt FiniteFiveFinish FiniteFiveOdd FiniteFiveMin FiniteSquareWeight FiniteSpanDoubleCost FiniteSpanDoublePair FiniteSpanDoubleRoom FiniteSpanDoubleFive FiniteSpanDoubleSix FiniteSlotMinimum FiniteSlotFive FiniteSlotSix FiniteSlotEither FiniteSlotPair FiniteSlotPairs FiniteSlotRoot FiniteSlotParity FiniteSlotCharge FiniteSlotPower FiniteSlotDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A large drop throughout one of two intervals

At a Peak (p,q,z) with z ≥ 27 put Y = a(z−1), j = slots(p,q,z).
Assume the one-sided condition and a passing test at Y+2. Write
A = a(pz−1), B = a(qz−1), P = Q_p(z−1), V = Q_q(z−1).
For j ≥ 2, after possibly exchanging p and q,

    j A (B + Q_q(z)(Y+2)) < (j+1) P V (Y+1)(Y+2).

Indeed the first rounded quotient is at least twice its pitch by
StepFirst. Multiplying its height estimate by Y+2 gives the left
side after scaling by the slot count. The additive term a(pq) costs
at most PV. See [OriginCharge](A211384Track22OriginCharge.lean).
For every k ≤ j the same orientation satisfies

    k Q_q(z) Y < (Y+1+3k) V.

In particular if 3k < Y then k Q_q(z) < 2V. If Y < 2(j+1) then

    Q_q(z) Y < 6V,      (A−PY)/P + (B−VY)/V < 7.

For every i in [p(z−1),pz), the previous row gives
V a(p(z−1)) ≤ Q_q(i) a(i). This forces

    Q_q(z) Y < 7 Q_q(i),      Y a(pz−1) < 7 M(pz).

For the second inequality take i = pz−1 and use Q_q(pz) < Q_q(z).
For composite z, excluding both orientations gives a failed test
and an earlier composite unit step. See
[FiniteOriginBlock](A211384Track22FiniteOriginBlock.lean).
The larger side moduli still require an argument.

For p = 2 in this high-slot range, if z has five distinct odd primes
then it has six or else it is even with exactly five odd primes
r < s < t < u < v, r ≤ 7, and either v < 93 or (r,s,t) = (3,5,7)
and u ≤ 19. See [FiniteSpanEvenCorner](A211384Track22FiniteSpanEvenCorner.lean).

At any 96 ≤ z < n with exactly three prime factors counted without
multiplicity, Prior n, 2Y < a(z) and a(2z) = M(2z), we have
2 Q₂(z) ≤ Y unless z = 30x with x ≥ 240 or z = 105x with x ≥ 192.
In the first case a(⌊6x/5⌋) < 2 multiplier(12x) and some d strictly
between 10x and 12x has at least four prime factors and
a(6x) a(10x) < d M(d). The second needs Q₂(10x) > a(14x) and a
corresponding index in (14x,15x]. See
[FiniteTieChainResult](A211384Track22FiniteTieChainResult.lean).

After FiniteSlotDescent and the core modules, run

```sh
for suffix in FiniteSpanEvenCover FiniteSpanEvenThird FiniteSpanEvenLarge FiniteSpanEvenFive FiniteSpanEvenTriple FiniteSpanEvenUpper FiniteSpanEvenTail FiniteSpanEvenForty FiniteSpanEvenNinety FiniteSpanEvenEnd FiniteSpanEvenCorner FiniteTieTriple FiniteTieTransfer FiniteTieThirty FiniteTieThirtyStep FiniteTieChain FiniteTieChainResult FiniteOriginBlock
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Growth over the entire doubling interval

Take a passing Peak (2,q,z) with z ≥ 27, Y = a(z−1), the one-sided
condition at Y+2 and Y < 2(slots(2,q,z)+1). Put w = z−1.
[FiniteHalfBranch](A211384Track22FiniteHalfBranch.lean) gives
at least one of the following.

* Y a(qz−1) < 7 M(qz) and some d in (w,2w] has **five distinct odd
  prime factors** and Y³ < 8 d M(d).
* Y a(2z−1) < 7 M(2z) and 5 Y³ < 51 a(qw).

In particular if z is composite, absence of such a d and
7 M(2z) ≤ Y a(2z−1) give a failed proposal and an earlier unit step.

For the first branch the forced drop gives 5 Y³ < 51 a(2w).
If 8 d M(d) ≤ C throughout (w,2w], the greedy increments satisfy

    32 w² (a(i)−a(w)) ≤ (6wi−i²−5w²) C

for w ≤ i ≤ 2w by [FiniteHalfSum](A211384Track22FiniteHalfSum.lean).
At i = 2w this gives 32 a(2w) ≤ 32 Y + 3 C. Taking C = Y³ is
impossible. For every such d with Y³ < 8 d M(d), the estimates in
[FiniteHalfOdd](A211384Track22FiniteHalfOdd.lean) give five odd primes.
To meet the exact cutoff w, the case of two least primes 11 and 13
uses a(11x)³ ≤ a(60x) a(45x) a(x), obtained at bases x,3x,5x.

[OriginProject](A211384Track22OriginProject.lean) also transfers a
drop k Q_p(rx) < b Q_p(rx−1) to the quotient comparison at qx and
d(rx−1), whenever d(rx−1) < qrx and either p is odd or r,d are odd.
This holds at any Peak (p,q,rx) with rx ≥ 3, r > 1 and d positive.

### A lower bound of 19795230 in the four-odd-prime case

At a passing binary Peak with z ≥ 26, the one-sided and high-slot
hypotheses above and fewer than five distinct odd primes dividing z,
write z = 210tv as in OddWindow. Then t = 11 or 13, a(z/2) differs
from its modulus, and at d equal to z/2−1 or z/2−2 we have

    a(105tv−3) a(28tv) a(140v) < 48 M(d).

This uses the two resets at z,2z and the earlier quotient comparisons.
[FiniteSpanEvenThreeNear](A211384Track22FiniteSpanEvenThreeNear.lean)
also handles an extra prime u ≥ 39 in this family, with a factor
Q₃(140tv/u) on the right. When u ≥ 300 or the extra prime is absent,
[FiniteSpanNearMinimum](A211384Track22FiniteSpanNearMinimum.lean)
forces five distinct odd primes dividing d. In increasing order
their first three are at least 11,17,19 respectively. For d below
9897613 the largest could be at most 122. A kernel-checked search
of these prime products and their multiples in
[FiniteNearCert](A211384Track22FiniteNearCert.lean) rules out the
two residues modulo 1155 and 1365. Thus z ≥ 19795230.
[FiniteNearPeak](A211384Track22FiniteNearPeak.lean) gives descent
below this cutoff for composite z in the four-odd-prime case.
The cutoff is conditional and applies to the base of a Peak.

For odd z with exactly three prime factors as in FiniteTieChainResult,
the exception now requires z = 105x with x ≥ 358. A second interval
(21x,42x) contains a modulus at d with at least five odd primes and
a(21x) a(14x) a(10x) < 8d M(d). See
[FiniteTieOddResult](A211384Track22FiniteTieOddResult.lean).

### Unequal endpoint quotients at prime squares

Let p = 2j+1 ≥ 324 be prime, b = pj and e = b+j. Suppose Prior (p²),
a unit at p² and a(p²) = a(p)^m. If a(p(p−1)) + a(p) = a(p²), then

    Q₂(b) ≠ Q₂(e).

Equality would give k = Q₂(b) = Q₂(j) ≥ 37 and k dividing m.
Throughout [b,e] the doubling quotients would be at most k. Transferring
these bounds to smaller indices and grouping deletions by the least
prime gives m < k. See
[FiniteSquareFlatExclude](A211384Track22FiniteSquareFlatExclude.lean).
The argument has no upper cutoff on m. The short interval identity
and power hypothesis are still required.

After FiniteOriginBlock and the core modules, run

```sh
for suffix in FiniteSpanEvenThreeRoot FiniteSpanEvenThreeOne FiniteSpanEvenThreeWide FiniteSpanEvenThreeReduce FiniteSpanEvenThreeReset FiniteSpanEvenThreeShrink FiniteSpanEvenThreeNear FiniteSpanNearNoise FiniteSpanNearTwo FiniteSpanNearFour FiniteSpanNearPrice FiniteSpanNearOdd FiniteSpanNearEven FiniteSpanNearFifth FiniteSpanNearPack FiniteSpanNearLoose FiniteSpanNearWide FiniteSpanNearTriple FiniteSpanNearCorner FiniteSpanNearMinimum FiniteTieOddRise FiniteTieOddWeight FiniteTieOddWindow FiniteTieOddGroups FiniteTieOddOffset FiniteTieOddFit FiniteTieOddFour FiniteTieOddPairs FiniteTieOddFive FiniteTieOddResult FiniteSquareFlat FiniteSquareFlatCost FiniteSquareFlatLimit FiniteSquareFlatExclude FiniteHalfLarge FiniteHalfSmall FiniteHalfFour FiniteHalfTriple FiniteHalfFive FiniteHalfOdd FiniteHalfSum FiniteHalfRise FiniteHalfBranch FiniteNearCert FiniteNearProduct FiniteNearLimit FiniteNearPeak
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A full square at a large slot count

Take a passing Peak (p,q,z) with z ≥ 27 and the one-sided bound at
Y+2. Write Y = a(z−1), X = a(z), j = slots(p,q,z), K = Q_p(z),
R = Q_p(qz). [OriginPricePeak](A211384Track22OriginPricePeak.lean)
gives, for j ≥ 2,

    4j K Y(Y+2) < (Y+1+3j) R X.

When Y < 2(j+1), [OriginScalePeak](A211384Track22OriginScalePeak.lean)
gives **K Y² < R X**, hence **Y² < M(z)**. For p = 2 both statements
hold with (Y+1)² in place of Y² by
[OriginSharpPeak](A211384Track22OriginSharpPeak.lean). The weighted
bound also yields k K Y < R² whenever 0 < k and k X ≤ R Y.
[FiniteScalePeak](A211384Track22FiniteScalePeak.lean) gives descent
for composite z if any of these required inequalities fails.

Here is the square estimate. Orient the sides as in ridgeBound,
write A = a(pz−1), B = a(qz−1), D = Q_q(z), L = previousRow,
and use U for the first rounded quotient. Then

    j U ((U−K)B + AD) < (j+1)L(U−K),    L ≤ R D X.

For p = 2 we have LY ≤ AB. The interior step before 2z pays for
a(2q) because Q_q(z−1) ≥ a(2q). Multiply the first comparison
by A, use AB ≥ LY and replace L by R D X after moving both terms
involving L to the same side. With W = (U−K) R X this gives

    j U A² + j U Y W < (j+1) A W.

As A ≤ U(Y+2), expanding in U(Y+2)−A bounds the right side
after multiplying by U(Y+2)². The linear term has the required
sign by (j+1)(Y+2) ≤ 2jY. Cancellation gives

    j U²(Y+2)² < (Y+2+2j) W.

Use U² ≥ 4K(U−K) and Y ≤ 2j+1. For odd primes the large drop
on at least one side gives LY ≤ AB + 3 Q_p(z−1) Q_q(z−1).
Scale A,B,L by Y, replace the lower endpoint by Y²−3 and take
the shift 2Y+3. The same calculation gives the full square.

### Three nearby odd factors and a uniform earlier modulus

At a passing binary Peak with the one-sided and large-slot hypotheses,
there are odd prime factors r < s < t of z with s < 9r and t < 3s.
There is no upper bound on the number of factors of z.
[FiniteSpanSparseThirdPeak](A211384Track22FiniteSpanSparseThirdPeak.lean)
uses products of earlier quotients. Starting at 2 and processing
each deletion d, move to the first admissible multiple of d above
or equal to the previous endpoint, then double it. Every ordering
must reach z by [FiniteSpanLoadHigh](A211384Track22FiniteSpanLoadHigh.lean).
The multiples used for these binary comparisons are odd.

Suppose z = 15tx < n with x positive, t a prime greater than five
and no odd primes besides 3,5,t dividing z. Assume Prior n,
a(2z) = M(2z) and a(z−1) < 2 Q₂(z). For t ≥ 200000000,
[FiniteTieFarResult](A211384Track22FiniteTieFarResult.lean) gives
d in (5tx,6tx] with at least four distinct prime factors and

    a(3tx) a(5tx) < Q₂(15x) d M(d).

For sufficiently large t, uniformly in x, d has four odd primes
or d = 210y and an index in (35y,42y] has four odd primes and
satisfies the second bound in
[FiniteTieWeightedResult](A211384Track22FiniteTieWeightedResult.lean).

### A short interval and bounded widths at prime squares

If Prior n, 2x < n, x ≥ 96 and Q₂ ≤ k with k ≥ 3 throughout
[x−47,x], then a(2x) ≤ x k^(6⌊log₂x⌋+2). Also Q₂(d) ≤ k² for
positive d with 4d+46 ≤ x. See
[FiniteSquareWindow](A211384Track22FiniteSquareWindow.lean).

Take prime p = 2j+1, Prior (p²), a unit at p² and a(p²) = a(p)^m.
If Q₂(pj) = Q₂(pj+j) and

    a(p²) − a(p(p−1)) = a(p)(1 + r a(p−1)),

then for any fixed upper bound on r and sufficiently large p,
r = 1 and m is even. See
[FiniteSquareWidthFixed](A211384Track22FiniteSquareWidthFixed.lean).

After FiniteNearPeak and the core modules, run

```sh
for suffix in FiniteTieLane FiniteTieLanePair FiniteTieLaneResult FiniteTieFar FiniteTieFarPair FiniteTieFarInterval FiniteTieFarPay FiniteTieFarSmall FiniteTieFarGroup FiniteTieFarWide FiniteTieFarResult FiniteTieFour FiniteTieFourResult FiniteTieFarLanes FiniteTieFarShift FiniteTieFarOdd FiniteTieFarSpecial FiniteTieFarFee FiniteTieFarShape FiniteTieWeight FiniteTieWeightedPair FiniteTieWeightedRounding FiniteTieWeightedTriple FiniteTieWeightedFour FiniteTieWeightedShift FiniteTieWeightedOdd FiniteTieWeightedFee FiniteTieWeightedShape FiniteTieWeightedDown FiniteTieWeightedResult FiniteSpanLoad FiniteSpanLoadHigh FiniteSquareWindow FiniteSpanSparse FiniteSpanSparseList FiniteSpanSparsePrime FiniteSpanSparsePeak FiniteSpanSparseThird FiniteSpanSparseThirdList FiniteSpanSparseThirdDvd FiniteSpanSparseThirdPrime FiniteSpanSparseThirdPeak FiniteSquareWidth FiniteSquareWidthBound FiniteSquareWidthFixed FiniteScalePeak
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Seven distinct primes at equal sides or a small multiplier

Take a Peak (p,q,z), z ≥ 26, with the one-sided inequality and a
passing test at Y+2, where Y = a(z−1). Let j = slots(p,q,z) and
m = multiplier(pqz). If Y < 2(j+1) and **either p = q or 2m ≤ z**,
then z has at least seven distinct prime divisors. In particular
z ≥ 510510 and if z is odd then z ≥ 4849845. See
[FiniteSlotSeven](A211384Track22FiniteSlotSeven.lean) and
[FiniteSevenMinimum](A211384Track22FiniteSevenMinimum.lean).

In the equal case we have Q_p(z) Y < 6 Q_p(z−1) on both sides.
Multiplying these drops and comparing with the previous row gives

    Y³ < 36 M(z).

This removes the multiplier from the earlier cubic estimate.
The earlier five-prime bounds give six distinct prime factors.
At exactly six primes, [FiniteSixUpper](A211384Track22FiniteSixUpper.lean)
and [FiniteSevenRoot](A211384Track22FiniteSevenRoot.lean) give

    8z M(z) ≤ Y³,    a(⌊√z⌋) M(z) ≤ Y³.

For an odd least prime the first four deletions use the quadratic
bound and the last two share one copy of Y using Prior at the
least prime twice. For an even base the five odd deletions split
into a triple and a pair. Even if the last prime is arbitrarily
large, shifting the smaller deletion in the pair to a suitable odd
multiple retains a factor at least a(⌊√z⌋).

By uniform quotient growth, for each fixed b,k the seven-prime
conclusion holds for all sufficiently large z when m ≤ b z^k.
[FiniteSevenPower](A211384Track22FiniteSevenPower.lean) gives descent
at composite bases with at most six primes in this range if
2 Q_p(qz)² M(z) ≤ m Q_p(z)² Y. This last condition is only needed
for the small-slot case.

### Four nearby primes without a cap on the number of factors

For the same passing Peak with Y < 2(j+1), let W(c) mean that z has
four distinct odd prime divisors r < s < t < u with u < c r.
[FiniteSpanWindowPeak](A211384Track22FiniteSpanWindowPeak.lean)
proves the following.

* For p = 2 we have W(2744).
* For even z we have W(216) or 210 divides z.
* For odd z we have W((2l)³), where l is the least prime factor of z.

At a binary Peak one can also force pairwise coprime divisors of
G/gcd(G,C). For fixed k,t and sufficiently large z, even under the
weaker condition Y < 3(j+1), select an integer m with
m^12 ≤ z ≤ (2m)^12 and Q₃(m) > t. There is a set of odd prime
divisors of z containing 3 and 5 or containing r < s < u with
s < 6r and u < 2s. Each selected r has an associated factor

    e_r > r^k Q₃(m),    e_r divides G/gcd(G,C).

For distinct selected r,s we have gcd(e_r,e_s) = 1 and e_r divides
both H(2,s,z/s) and H(2,s,z/(rs)). Each z/r also satisfies
(z/r)³ ≥ z. See [FiniteTieLiftPeak](A211384Track22FiniteTieLiftPeak.lean)
and [FiniteTieLiftResult](A211384Track22FiniteTieLiftResult.lean).

### An explicit bound from a single tripling quotient

If Prior n, t ≥ 10, d ≥ 3 and dt < n then

    a(t) ≤ t Q₃(t)^(3⌊log₂t⌋),    a(dt) < Q_d(t)^(4⌊log₂t⌋+2).

Thus if a(dt)−a(d(t−1)) ≤ w and w^(4⌊log₂t⌋+2) ≤ a(dt),
then w < Q_d(t) < Q_d(t−1). See
[FiniteSquareThird](A211384Track22FiniteSquareThird.lean).
For a square p² ≥ 100, Prior (p²), w ≥ 3 and

    a(p²)−a(p(p−1)) ≤ w,    w^(8(⌊log₂p⌋+1)+3) ≤ a(p²),

this strict decrease holds at every such d,t with
p(p−1) ≤ d(t−1) < dt < p². No primality or power condition is
needed in that result. For doubling, the unit-step version in
[FiniteSquareStrict](A211384Track22FiniteSquareStrict.lean)
excludes the last 47 indices of the half interval from its conclusion.

After FiniteScalePeak and the core modules, run

```sh
for suffix in FiniteEqualSix FiniteSixCost FiniteSixOdd FiniteSixEven FiniteSevenFactors FiniteSixUpper FiniteSlotSeven FiniteSixPair FiniteSixSqrt FiniteSevenRoot FiniteSevenPower FiniteSpanGroup FiniteSpanGroupSplit FiniteSpanGroupBound FiniteSpanGroupPrimes FiniteSpanGroupFront FiniteSpanGroupBinary FiniteSpanGroupBinaryFront FiniteSpanGroupBinaryHigh FiniteSpanGroupOddSet FiniteSpanGroupOddDvd FiniteSpanGroupOddGap FiniteSpanGroupOddPair FiniteSpanGroupOddFront FiniteSpanGroupOddHigh FiniteSpanGroupPeak FiniteSpanGroupOddBase FiniteSpanGroupOddLeast FiniteSpanGroupOddPrice FiniteSpanGroupEvenPair FiniteSpanGroupEvenThree FiniteSpanGroupEvenFront FiniteSpanGroupEvenHigh FiniteSpanGroupAnyPeak FiniteSpanWindow FiniteSpanWindowCharge FiniteSpanWindowBound FiniteSpanWindowSkip FiniteSpanWindowFront FiniteSpanWindowVirtual FiniteSpanWindowOddHigh FiniteSpanWindowHigh FiniteSpanWindowLeast FiniteSpanWindowPeak FiniteTieFund FiniteTieFundStep FiniteTieFundAll FiniteTieFundCap FiniteTieFundClean FiniteTieFundCover FiniteTieFundBasis FiniteTieFundUnique FiniteTieFundShare FiniteTieFundCluster FiniteTieFundWitness FiniteTieFundSlots FiniteTieFundRoute FiniteTieFundCharge FiniteTieFundNet FiniteTieFundExact FiniteTieFundProduct FiniteTieFundLight FiniteTieFundTiny FiniteTieFundSparse FiniteTieFundSplit FiniteTieFundScale FiniteTieFundPolynomial FiniteTieFundPeak FiniteTieCut FiniteTieCutCross FiniteTieCutWeight FiniteTieCutPrimary FiniteTieCutDense FiniteTieCutRows FiniteTieCutLower FiniteTieCutResult FiniteTieCutPeak FiniteTieLift FiniteTieLiftScale FiniteTieLiftCost FiniteTieLiftReady FiniteTieLiftDense FiniteTieLiftResult FiniteTieLiftPeak FiniteSquareStrict FiniteSevenMinimum FiniteSquareTripling FiniteSquareThird
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Eight primes or a cluster starting at five or above

At a Peak (p,q,z) with z ≥ 26 put Y = a(z−1), m = multiplier(pqz)
and j = slots(p,q,z). Assume the one-sided condition and a passing
test at Y+2. If Y < 2(j+1) and either p = q or 2m ≤ z, then

* z has at least eight distinct prime divisors, or
* z has exactly seven distinct prime divisors l < r < s < t < u < v < w,
  with l ≥ 5 and u ≤ l².

Consequently **z ≥ 9699690** and **odd z ≥ 37182145**. See
[FiniteEightMinimum](A211384Track22FiniteEightMinimum.lean).
At a composite base outside both cases, with the same bound on m
or equal sides, [FiniteEightPeak](A211384Track22FiniteEightPeak.lean)
gives descent if 2 Q_p(qz)² M(z) ≤ m Q_p(z)² Y whenever 2(j+1) ≤ Y.
For any fixed b,k the conclusion extends to m ≤ b z^k and all
sufficiently large z by uniform growth in
[FiniteEightPower](A211384Track22FiniteEightPower.lean).

Under Prior n alone, if 2869 ≤ z ≤ n is even and has exactly seven
distinct prime factors then z a(⌊√z⌋) M(z) ≤ Y³. Use two triples of
doubling quotients after removing 2. For the second triple with
bases i ≤ j ≤ k, start near j/4 at an odd multiple of i, then use
3j and either 5k or 7k. See
[FiniteSevenTriple](A211384Track22FiniteSevenTriple.lean).
For odd z with seven primes as above and u > l² the first four
deletions use two copies of Y. The final three fit under Y since
l³ z/(lu) < z. In this case both 8z M(z) and a(⌊√z⌋) M(z) are at
most Y³ by [FiniteSevenOddUpper](A211384Track22FiniteSevenOddUpper.lean).

### Three incomparable earlier steps without a support bound

Fix b ≥ 3 and natural c,k. For all sufficiently large d under
Prior n with d ≤ 2u, 5d ≤ 6v, v < n and

    a(u) a(v) < c d^k M(d),

write d = l x for its least prime l. There are three distinct
primes r dividing x, each with a divisor i_r > 1 of x/r that contains
the other two primes to their full multiplicities in x. In particular
these divisors are pairwise incomparable. For each m = l i_r we have

    m < x,   a(m) does not divide a(x),   multiplier(m) > b,
    b a(m) ≤ (b+1) a(m−1).

[FiniteTieSliceCrossUniform](A211384Track22FiniteTieSliceCrossUniform.lean)
proves this using a minimal cover by deletions. For a sufficiently
large composite base z in the large-slot case above take d = z and
u = v = z−1, since Y² < M(z). Failure of the triple then gives a
failed proposal and an earlier composite unit step by
[FiniteTieSliceCrossPeak](A211384Track22FiniteTieSliceCrossPeak.lean).
This application works without any condition on the top multiplier.

For p = 2, [FiniteSpanWindowFiveAll](A211384Track22FiniteSpanWindowFiveAll.lean)
also forces 2310 or 2730 to divide z or five distinct odd primes
dividing z with largest less than C times smallest. The constant C
is 1296 if 6 divides z, 20736 for other even z and 58⁴ for odd z.

After FiniteSquareThird and the core modules, run

```sh
for suffix in FiniteSevenCost FiniteSevenTriple FiniteSevenEven FiniteEightFactors FiniteSevenExact FiniteSevenOddTriple FiniteSevenOdd FiniteSevenOddUpper FiniteSevenCluster FiniteEightPeak FiniteEightPower FiniteEightMinimum FiniteSpanWindowFiveCharge FiniteSpanWindowFiveFront FiniteSpanWindowFiveFull FiniteSpanWindowFiveDouble FiniteSpanWindowFiveMove FiniteSpanWindowFivePrice FiniteSpanWindowFiveEven FiniteSpanWindowFiveHigh FiniteSpanWindowFivePeak FiniteSpanWindowFiveVirtual FiniteSpanWindowFiveCube FiniteSpanWindowFiveOdd FiniteSpanWindowFiveOddHigh FiniteSpanWindowFiveBinary FiniteSpanWindowFiveOddPeak FiniteSpanWindowFiveThird FiniteSpanWindowFiveThirdFront FiniteSpanWindowFiveThirdHigh FiniteSpanWindowFiveAll FiniteTieSlice FiniteTieSliceRows FiniteTieSlicePower FiniteTieSliceChain FiniteTieSliceCover FiniteTieSliceCost FiniteTieSliceSparse FiniteTieSliceActive FiniteTieSliceCharge FiniteTieSliceDepth FiniteTieSliceNew FiniteTieSliceNewDense FiniteTieSliceNewLoss FiniteTieSliceNewPeak FiniteTieSliceGap FiniteTieSliceSpacing FiniteTieSliceLeast FiniteTieSliceOverlap FiniteTieSlicePair FiniteTieSliceClash FiniteTieSliceModulus FiniteTieSliceSparseRows FiniteTieSliceShift FiniteTieSliceShiftDense FiniteTieSliceShiftResult FiniteTieSliceShiftSquare FiniteTieSliceCrossPair FiniteTieSliceCrossShift FiniteTieSliceCrossResult FiniteTieSliceCrossPeak FiniteTieSliceCrossOdd FiniteTieSliceCrossBoth FiniteTieSliceCrossUniform
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Prime divisors of the actual decrease after rounding

At a binary Peak (2,q,z) write Y = a(z−1), m = multiplier(2qz),
D = Q₂(z)/gcd(Q₂(z),Q₂(qz)) and S = G/gcd(G,C). Thus D is the
denominator of Q₂(qz)/Q₂(z) in lowest terms. Fix natural k,e.
Suppose z is sufficiently large, the test satisfies the one-sided
condition at Y+2, it passes there and Y < k(slots(2,q,z)+1).

For **every** positive j,y with y⁸ ≤ 2z and mj ≤ (2z)^e a(y),

    D/gcd(D,j) has at least three distinct prime divisors,
    or 15 divides z and it has at least two distinct prime divisors.

In particular this holds for D itself whenever m ≤ z^e.
[FiniteSharePeak](A211384Track22FiniteSharePeak.lean)
also proves descent for a composite z if this count fails.

Here is the mechanism. The exact denominator is S/gcd(S,m).
At a binary reset, cover the modulus M(2z) by prime deletions,
allowing the common factor K₂(qz) m j and a power of b! at each
earlier term, for any fixed b ≥ 3. The power increases with the
binary logarithm of the index. If the necessary deletions were
sufficiently separated, the product of their doubling quotients
times the extra cost would fit below Y. This contradicts the
slot inequality since slots+1 ≤ S. See
[FiniteShareGap](A211384Track22FiniteShareGap.lean).

A minimal cover assigns distinct primes to the necessary deletions.
For each prime t from the resulting pair or triple there is an
earlier i dividing z, with 1 < i, 2i < z, such that t divides

    multiplier(2i),    D/gcd(D,j),    Q_q(z)/gcd(Q_q(z),Q_q(2i) m j).

The earlier indices i are incomparable under divisibility and
b a(2i) ≤ (b+1) a(2i−1). See
[FiniteShareTrace](A211384Track22FiniteShareTrace.lean) and
[FiniteShareUniform](A211384Track22FiniteShareUniform.lean).

For general weighted moduli as in FiniteTieSliceCrossUniform,
[FiniteTieFreeEarly](A211384Track22FiniteTieFreeEarly.lean)
gives at least three distinct prime factors of K_l(x)/gcd(K_l(x),j)
for every 0 < j ≤ d^e a(y) with 0 < y and y⁸ ≤ d, where d = l x
and l is its least prime divisor.

### A predecessor with five nearby prime factors

At a binary Peak under the passing and one-sided conditions with
z ≥ 26 and Y < 2(slots+1), either five odd prime divisors of z lie
within a factor of 58⁴ or z = 210x with x = 11v or 13v. In the latter
alternative a(z/2) differs from its modulus. One of z/2−1 and z/2−2
has five odd prime divisors within a factor of 1296 if even, or
(2p)⁴ if odd with least prime p ≥ 11. The conclusion permits any
number of further prime divisors of z. See
[FiniteSpanWindowPrePeak](A211384Track22FiniteSpanWindowPrePeak.lean).

### Two doubling quotients control an entire prefix

Under Prior n, if 81 ≤ x, x+5 ≤ y ≤ 2x and 2y ≤ n then

    a(2y) < (Q₂(y) Q₂(x))^(13⌊log₂x⌋+2).

For a single multiple e of 15, e ≥ 45 and 2e < n, we also have
a(e) ≤ e Q₂(e)^(12⌊log₂e⌋). See
[FiniteSquareCollide](A211384Track22FiniteSquareCollide.lean) and
[FiniteSquareFifteen](A211384Track22FiniteSquareFifteen.lean).
At a binary Peak with q ≥ 5 and z ≥ 26, a passing one-sided test
implies the first bound with y = qz and x = qz−5 even if Q₂(x)
is replaced by ⌊(a(2z)−1)/(2Y)⌋. See
[FiniteSquareCeiling](A211384Track22FiniteSquareCeiling.lean).

After FiniteTieSliceCrossUniform and the core modules, run

```sh
for suffix in FiniteTieSliceAssign FiniteTieSliceOwner FiniteTieSliceDiscount FiniteTieSliceOrigin FiniteTieSliceDistinct FiniteTieSliceCollect FiniteTieSliceTriple FiniteTieSliceTriplePeak FiniteTieTrim FiniteTieFree FiniteTieFreeEntry FiniteTieFreeOrigin FiniteTieFreeCollect FiniteTieFreePower FiniteTieFreeTrace FiniteTieFreeUniform FiniteTieFreeTriple FiniteTieFreeQuotient FiniteTieFreeGap FiniteTieFreeEarlier FiniteTieFreeEarly FiniteSquareFifteen FiniteSquareCollide FiniteSquareCeiling FiniteSpanWindowTail FiniteSpanWindowTailBase FiniteSpanWindowTailSplit FiniteSpanWindowTailPrice FiniteSpanWindowTailPay FiniteSpanWindowTailFour FiniteSpanWindowTailFifth FiniteSpanWindowTailMinimum FiniteSpanWindowTailList FiniteSpanWindowTailPeak FiniteSpanWindowPreTriple FiniteSpanWindowPreRemove FiniteSpanWindowPreEvenFront FiniteSpanWindowPreEven FiniteSpanWindowPreOddFront FiniteSpanWindowPreOdd FiniteSpanWindowPrePeak FiniteShareDivide FiniteShareBinary FiniteShareGap FiniteShareLoss FiniteShareTrace FiniteShareUniform FiniteShareCount FiniteSharePeak
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Each earlier quotient leaves an obstruction

Use the binary Peak, passing one-sided test, slot bound and
size conditions on z, m, j, y from the preceding denominator result.
Put V = D/gcd(D,j). For every odd prime r dividing z put d = z/r.
[FiniteShareAll](A211384Track22FiniteShareAll.lean) proves that

    U = V/gcd(V,Q₂(d)) divides H(2,r,d) and U > 1.
    If r > 5 then U has at least two distinct prime divisors.

Here H is a(2z) divided by lcm(a(2d),a(z)). The proof uses
the earlier origin of each prime to show that a single remaining
prime would give a cover with two deletions. The only possible pair
is 3 and 5. The result holds for any number of prime factors of z.

If mj ≤ z^e and V has fewer than three distinct prime factors, write
z = 15t. Then a(3t)a(5t) < k m j a(6t). There is an index d with
5t < d ≤ 6t and

    a(3t)a(5t) < k 3^e d^(e+1) M(d).

For each fixed b ≥ 3 and sufficiently large z this d also satisfies
the earlier three-prime and odd-divisor restrictions. See
[FiniteShareReturn](A211384Track22FiniteShareReturn.lean).

### Origins for large moduli and a bound independent of the number of primes

For d = l x, l its least prime, in the weighted large-modulus
range of FiniteTieSliceCrossUniform, any cofactor left after removing
two prime powers from K_l(x) exceeds d^m a(y) for every fixed m and
0 < y with y⁸ ≤ d, once d is sufficiently large. See
[FiniteTieFreeDescent](A211384Track22FiniteTieFreeDescent.lean).
For any positive w with (6w)^(8ω(K_l(x))) ≤ d the three marked
origins can all be taken above w with prime powers exceeding a(w).
See [FiniteTieFreeFar](A211384Track22FiniteTieFreeFar.lean).

At a passing binary Peak with the one-sided condition, z ≥ 26
and q > z, Q_z(q) ≤ packCeiling(z)^(3⌊log₂ z⌋−1).
If Q₂(z−1) ≤ Q₂(z) then either of

* q ≥ z⁷ and a(z) ≤ 2 Q₂(z) Y,
* q ≥ z⁵ and a(z) ≤ 4Y

forces even z, 0 < tieGap(q,z) ≤ Q₂(q)/Q₂(z) and
2 tieGap(q,z) Y < a(z). See
[FiniteSquarePolynomial](A211384Track22FiniteSquarePolynomial.lean).

After FiniteSharePeak and the core modules, run

```sh
for suffix in FiniteTieFreeLcm FiniteTieFreeInitial FiniteTieFreePrice FiniteTieFreePriced FiniteTieFreeTwo FiniteTieFreeDescent FiniteTieFreeMany FiniteTieFreeFar FiniteShareThird FiniteSharePair FiniteShareInterval FiniteShareReturn FiniteSquareFrom FiniteSquareCharge FiniteSquarePolynomial FiniteShareSingle FiniteShareMate FiniteShareDeleted FiniteShareAll
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two primes determine the exact source indices

Keep the binary Peak assumptions of FiniteShareAll, with
V = D/gcd(D,j) and c = kmj. If V has fewer than three distinct prime
factors then z = 15t and V has exactly two prime factors r and s.
They can be ordered so that

* the only SideSource for r is at 10t and the only one for s is at 6t,
* there exist powers r^h and s^l dividing V and respectively
  multiplier(10t) and multiplier(6t), with
  a(⌊t/2⌋) < c min(r^h,s^l).

See [FiniteShareLockedPeak](A211384Track22FiniteShareLockedPeak.lean).
If mj ≤ z^e, then for each fixed natural b, for all sufficiently
large z and for both i = 6t and i = 10t,

    z^b < multiplier(i),    z^b a(i) ≤ (z^b+1) a(i−1).

In particular the required large modulus in FiniteShareReturn can
be taken **strictly inside** the interval 5t < d < 6t. See
[FiniteShareCalm](A211384Track22FiniteShareCalm.lean) and
[FiniteShareInterior](A211384Track22FiniteShareInterior.lean).

To see why the two sources are rigid, let i ≥ j' be their half
indices. Their complementary factors u = z/i and v = z/j' are
coprime since a common prime would give a single deletion covering
both. The corresponding doubling intervals overlap, so u < v < 2u.
For u ≥ 7 the larger interval can be shifted by 3 and the smaller
left in place, which is impossible. The pair 5,7 fails the two
deletion test. At 5,9 write z = 45h and use

    a(10h) a(18h) ≤ a(12h) a(18h) ≤ a(36h) a(6h).

Only 3,5 remains. A similar comparison bounds the part of each
power that could already have appeared at a proper divisor.

### Three large origins without a bound on the number of prime factors

In the weighted large-modulus range for d = p x, fix the least
prime p and natural k. For sufficiently large x, each of three
marked origins p i can be chosen with

    x^k < i^(k+1),    (x/i)^(k+1) < x.

In particular x has three distinct prime divisors each with
(k+1)st power less than x. See
[FiniteTieForceTriple](A211384Track22FiniteTieForceTriple.lean)
and [FiniteTieForceDescent](A211384Track22FiniteTieForceDescent.lean).
The size cutoff depends on p, k and the parameters of the weight.

### A seventh power cutoff independent of jump size

At a passing binary Peak with the one-sided bound, z ≥ 26 and
q ≥ z⁷, [FiniteSquareSeventh](A211384Track22FiniteSquareSeventh.lean)
gives Q₂(d) Q_z(q) ≤ a(q) for all 1 < d ≤ z. Consequently
Q₂(z−1) ≤ Q₂(z) forces the even-base and tieGap conclusions
of FiniteSquarePolynomial with no extra bound on a(z)/Y.
For a widest Peak with odd z or fewer than three distinct prime
divisors of z this forces Q₂(z) < Q₂(z−1).

After FiniteShareAll and the core modules, run

```sh
for suffix in FiniteSquareSeventh FiniteTieForce FiniteTieForceWeight FiniteTieForceOwed FiniteTieForcePaid FiniteTieForceDouble FiniteTieForceOdd FiniteTieForceSquare FiniteTieForceFee FiniteTieForceRoot FiniteTieForceLimit FiniteTieForceFraction FiniteTieForceCap FiniteTieForceUniform FiniteTieForceDeep FiniteTieForceChunk FiniteTieForceHidden FiniteTieForceVisible FiniteTieForceShade FiniteTieForceShadow FiniteTieForceBudget FiniteTieForceScale FiniteTieForcePush FiniteTieForcePair FiniteTieForceTwo FiniteTieForceLength FiniteTieForceBeyond FiniteTieForceTriple FiniteTieForceDescent FiniteShareOrigins FiniteShareOverlap FiniteShareLarge FiniteShareRigid FiniteSharePart FiniteSharePower FiniteShareLocked FiniteShareLockedPeak FiniteShareCalm FiniteShareInterior
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Prime clusters forced by the simultaneous jumps

At a Peak (p,q,z), write Y = a(z−1), J = slots(p,q,z),
m = multiplier(pqz), R = a(⌊√z⌋). Suppose z ≥ 27, the test
at Y+2 is one-sided and passes, and Y < 2(J+1). Write z = rx
with r the least prime factor of z. A cluster of ratio h has
largest member strictly less than h times its smallest member.
All the clusters below consist of distinct prime divisors of x
strictly greater than r.

* If 16m ≤ R or p = q, there is a cluster of three of ratio r.
* If p = 2 and 32m ≤ R², there is a cluster of four of ratio
  4 when r = 2 and ratio r otherwise.
* If p = 2, 32m² ≤ R³, and a(z) ≤ Q₂(z) a(d) for some d < z,
  the latter cluster has at least five members. The last
  inequality holds with d = 2z/3 when 15 divides z and q ≥ 19.

The multiplier bounds hold for each fixed polynomial upper bound
on m once z is sufficiently large. The negations of the required
clusters give descent for composite z in
[FiniteScaleDescent](A211384Track22FiniteScaleDescent.lean).

To prove these bounds, colour the intervals [i,ri) at deletions
i = x/s with s a prime other than r. Intervals of the same colour
are disjoint. The product of their quotients costs at most Y,
and at most Y/R in every colour except possibly one. Indeed at
least four distinct primes divide z, so any two different
deletions i,j satisfy ij ≥ z. For the simultaneous resets at z
and 2z use [i,4i) if r = 2 and [2i,2ri) otherwise.
[FiniteScaleTwoCluster](A211384Track22FiniteScaleTwoCluster.lean)
proves the resulting bound with any number of colours.
The lower estimates are Y³ < 16m a(z), Y⁴ < 32m a(2z) and,
given the additional comparison at d, Y⁵ < 32m² a(2z).

There are two additional restrictions in the binary case.
If Q₂(z)Y < 6Q₂(z−1) then for the unique positive k with
6^((k−1)²) < z ≤ 6^(k²), we have q < 24·6^(8k).
For t ≥ 3 and j positive, q ≥ 24·(6^(j(j+1)) t)^4 forces
j prime divisors above t within a factor of 6^(j+1).
See [FiniteSpanGridSqrt](A211384Track22FiniteSpanGridSqrt.lean)
and [FiniteSpanGridBunch](A211384Track22FiniteSpanGridBunch.lean).
In the case Q₂(z−1) ≤ Q₂(z), if q ≥ z⁷ and P ≥ 2q is prime with
q(z−1) ≤ k(P−1) < kP < qz, then Qₖ(P−1) = Qₖ(P) is divisible
by a(k). See [FiniteSquareCarry](A211384Track22FiniteSquareCarry.lean).

Finally, fix r and s ≥ 1. If x ≤ (⌊log₂ Y⌋)^s and x is sufficiently
large, then for each t with (4(t+1))^(2s(2s+1)) < x, three earlier
multipliers at indices ri with i dividing x must supply pairwise
coprime factors greater than 2^t. Each index satisfies
(x/i)^(2s+1) < x. See
[FiniteTieSupplyDescent](A211384Track22FiniteTieSupplyDescent.lean).
These conditions do not yet exclude every large jump.

After FiniteShareInterior and the core modules, run

```sh
for suffix in FiniteSpanProjectWindow FiniteSpanProjectFan FiniteSpanProjectColor FiniteSpanProjectBound FiniteSpanProjectPoints FiniteSpanProjectCover FiniteSpanProjectNeighbors FiniteSpanProjectCluster FiniteSpanProjectDouble FiniteSpanProjectThree FiniteSpanProjectPrice FiniteSpanProjectEdges FiniteSpanProjectCut FiniteSpanProjectStar FiniteSpanProjectCeiling FiniteSpanProjectShift FiniteSpanProjectThird FiniteSpanProjectTernary FiniteSpanProjectSeparate FiniteSpanProjectChain FiniteSpanProjectTriple FiniteSpanProjectPeak FiniteTieSupply FiniteTieSupplyCut FiniteTieSupplyHeavy FiniteTieSupplyPrime FiniteTieSupplyTotal FiniteTieSupplyRoot FiniteTieSupplyGrowth FiniteTieSupplySelect FiniteTieSupplyTriple FiniteTieSupplyFloor FiniteTieSupplyRatio FiniteTieSupplyLog FiniteTieSupplyUniform FiniteTieSupplyExtra FiniteTieSupplyPrice FiniteTieSupplyGap FiniteTieSupplyMin FiniteTieSupplyChosen FiniteTieSupplySlice FiniteTieSupplyRows FiniteTieSupplyFresh FiniteTieSupplyFamily FiniteTieSupplyCost FiniteTieSupplyBase FiniteTieSupplyPower FiniteTieSupplyDescent FiniteSquareCarry FiniteOriginChain FiniteOriginPacket FiniteSpanGridPoints FiniteSpanGridCover FiniteSpanGridLocal FiniteSpanGridVacant FiniteSpanGridSplit FiniteSpanGridTail FiniteSpanGridSheet FiniteSpanGridFloor FiniteSpanGridDouble FiniteSpanGridEdges FiniteSpanGridStar FiniteSpanGridCeiling FiniteSpanGridShift FiniteSpanGridThird FiniteSpanGridSeparate FiniteSpanGridTriple FiniteSpanGridPeak FiniteSpanGridRoot FiniteSpanGridPower FiniteSpanGridEnvelope FiniteSpanGridSelect FiniteSpanGridChoice FiniteSpanGridFast FiniteSpanGridSqrt FiniteSpanGridBurst FiniteSpanGridLean FiniteSpanGridBlock FiniteSpanGridSparse FiniteSpanGridBunch FiniteScaleWidth FiniteScaleRoots FiniteScaleRemainder FiniteScalePacket FiniteScaleCost FiniteScaleDouble FiniteScaleTwice FiniteScaleTwoCluster FiniteScalePowers FiniteScaleCombined FiniteScaleDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Using all three resets to bound the top modulus

Keep the same Peak, passing test, one-sided condition, Y, J, m,
R, r, x and high-slot inequality as above. The bound on Y³ improves
to Y³ < 3m a(z) without any additional assumptions. For p ≥ 3
the upper bound a(z) ≤ Q_p(qz) a(⌈z/2⌉) gives

    Y³ < 9m² Q_p(z),    Y⁶ < 27m³ a(pz).

For q ≥ 3, every lower estimate Y^k < c a(pz) also implies

    Y^(k+2) < 3 c m² M(pqz).

See [OriginRungProduct](A211384Track22OriginRungProduct.lean) and
[OriginRungTop](A211384Track22OriginRungTop.lean).
In particular if p and q are odd, Y⁸ < 81m⁵ M(pqz).

Because a(z), a(pz), a(qz) all equal their respective moduli, a
common multiple of a(pqz/s) over just the prime divisors s of z
is divisible by M(pqz). This remains true when p = q and when
one or both divide z. See
[OriginRungCover](A211384Track22OriginRungCover.lean).
Applying the interval argument to this cover gives the following
necessary clusters of prime factors of x strictly above r.

* For p ≤ r the ratio is r when p < r and r² when p = r. There
  must be three primes, five if p = q, and six if p ≥ 3 and
  27m³ ≤ R⁴.
* For pq < r and q ≥ 3, there must be six primes of ratio r
  when 96m³ ≤ R⁴, and eight when p ≥ 3 and 81m⁵ ≤ R⁶.
* Suppose p,q ≥ 3, p < r and pq is below the second distinct
  prime factor of z. Then 9m³ ≤ R³ forces four primes of ratio r.
  This uses Q_q(px) ≤ Q_q(z) to retain a(pqx) in the lower
  bound. See [FiniteRungSecond](A211384Track22FiniteRungSecond.lean).

[FiniteRungDescent](A211384Track22FiniteRungDescent.lean) gives
the descent criteria and uniform versions for m ≤ b z^k.

Write B(i) = ⌊log₂ a(i)⌋ + 1 for i > 0. Unconditionally
B(i)² ≤ i³ and B(i) = o(i^(3/2)) by
[FiniteTieMassLimit](A211384Track22FiniteTieMassLimit.lean).
At the peak there must be a prime s dividing z with

    (200 ⌊log₂ Y⌋)² < (98 B(z/s))² s³.

If x exceeds the depth cutoff in
[FiniteTieCubeDescent](A211384Track22FiniteTieCubeDescent.lean),
there is a proper divisor i of x with (x/i)^(k+1) < x and a
common factor e of multiplier(ri) and K_r(x) satisfying

    ⌊log₂ Y⌋³ < (⌊log₂ e⌋ + 1)³ (x/i)^4,

or r = 2, 3 divides x and this last inequality holds for i = x/3
with a common factor of Q₂(i) and K₂(x).

For p = 2 the large binary drop also forces many close odd divisors
above a variable threshold, as quantified in
[FiniteSpanGridDense](A211384Track22FiniteSpanGridDense.lean).
In the branch Q₂(z−1) ≤ Q₂(z) with q ≥ z⁷, let d be positive with
2^(24d+1) ≤ z. At least q/(⌊log₂ q⌋+1) − z² Q_z(q) distinct
primes P > 2q have some positive k divisible by d with 2k < z,
q(z−1) ≤ k(P−1) < kP < qz and Q_i(P−1) = Q_i(P) for every i
dividing k. This bound may be nonpositive. See
[FiniteSquareSimultaneous](A211384Track22FiniteSquareSimultaneous.lean).

After FiniteScaleDescent and the core modules, run

```sh
for suffix in FiniteTieMass FiniteTieMassTail FiniteTieMassFront FiniteTieMassBound FiniteTieMassBits FiniteTieMassUniversal FiniteTieMassInterval FiniteTieMassLarge FiniteTieMassLimit FiniteTieMassDescent FiniteSpanGridProducts FiniteSpanGridChoose FiniteSpanGridMany FiniteSpanGridDense FiniteSpanGridCrowd FiniteSquareBinomial FiniteSquareMany FiniteSquareChain FiniteSquareSimultaneous FiniteRungLower FiniteRungScale FiniteRungLift FiniteRungCluster FiniteRungNeed FiniteRungTop FiniteRungEight FiniteRungSplit FiniteRungSecond FiniteRungDescent FiniteTieCube FiniteTieCubeTail FiniteTieCubeList FiniteTieCubeRest FiniteTieCubeOdd FiniteTieCubeGain FiniteTieCubeTotal FiniteTieCubeSupply FiniteTieCubeSpike FiniteTieCubeThird FiniteTieCubeEither FiniteTieCubeDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Prime clusters at every power of the side prime

Keep the one-sided, passing, high-slot Peak hypotheses above.
Suppose p ≥ 3. For any positive k let F consist of the prime divisors
of z at most p^k other than p. Let B be the product of Q_p(z/r)
over r in F. By [FiniteRungPattern](A211384Track22FiniteRungPattern.lean),
whenever

    (9m²B)^k Y^(t+1) ≤ Y^(3k) R^t,

there are at least t+2 distinct prime factors of z above p^k with
largest strictly less than p^k times smallest. Here R = a(⌊√z⌋).
Indeed M(pz) = a(pz), so the product of the remaining quotients
times B is a multiple of Q_p(z). Each remaining quotient to the
kth power fits below Q_(p^k)(z/r) by Prior. If the required cluster
is absent the corresponding intervals can be coloured in t+1
colours, costing at most Y^(t+1)/R^t together. This contradicts
Y³ < 9m² Q_p(z).

* For empty F and 3m ≤ R this gives 3k+1 primes.
* If all r in F exceed p and each interval [r,pr) contains at most
  two members of F, then B R ≤ Y². Under 9m² ≤ R this gives k+1 primes.

[FiniteRungEvery](A211384Track22FiniteRungEvery.lean) gives the
contrapositive descent and proves both implications simultaneously
for every k once z is sufficiently large for any fixed polynomial
upper bound on m. If every prime divisor exceeds p^k, the total
number of prime factors without multiplicity exceeds k+2 even
without the multiplier bound by
[FiniteRungMany](A211384Track22FiniteRungMany.lean).

### A smaller unconditional exponent for the bit length

For every positive i the bit length B(i) of a(i) satisfies
B(i)³ ≤ i⁴ and B(i) = o(i^(4/3)). See
[FiniteTieParentLimit](A211384Track22FiniteTieParentLimit.lean).
At an even index 2x the proof pairs up the doubling quotients
at selected smaller indices to save a factor from the usual
product bound for the modulus. If Y² < M(z), then for some
r in tieCostList(z) it is necessary that

    (2000 ⌊log₂ Y⌋)³ < (987 B(⌊z/r⌋))³ r⁴.

See [FiniteTieParentDescent](A211384Track22FiniteTieParentDescent.lean).
In the high-slot setting, write z = rx for the least prime factor r.
Above the cutoff in
[FiniteTieFifthDescent](A211384Track22FiniteTieFifthDescent.lean)
some positive proper divisor i of x satisfies (x/i)^(k+1) < x and
there is a common factor e of multiplier(ri) and K_r(x) with

    ⌊log₂ Y⌋⁵ < (⌊log₂ e⌋+1)⁵ (x/i)⁷.

After FiniteTieCubeDescent and the core modules, run

```sh
for suffix in FiniteRungBits FiniteRungCost FiniteRungLocal FiniteRungQuot FiniteRungRepeat FiniteRungCount FiniteRungMany FiniteRungWidth FiniteRungPack FiniteRungPackSide FiniteRungBinary FiniteRungOddBase FiniteRungSubset FiniteRungTail FiniteRungRest FiniteRungEarly FiniteRungFront FiniteRungClash FiniteRungRoots FiniteRungPattern FiniteRungTriple FiniteRungEvery FiniteTieFifth FiniteTieFifthTail FiniteTieFifthOdd FiniteTieFifthTotal FiniteTieFifthSpike FiniteTieFifthDescent FiniteTieParent FiniteTieParentFee FiniteTieParentModulus FiniteTieParentOrder FiniteTieParentEven FiniteTieParentScale FiniteTieParentLength FiniteTieParentCut FiniteTieParentSmall FiniteTieParentRaise FiniteTieParentLimit FiniteTieParentDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A gap at the least prime for every pair of sides

Again suppose the one-sided test passes at Y+2 with z ≥ 27 and
Y < 2(J+1). Write z = rx with r its least prime divisor and x > 1.
For each k ≥ 2, define

| r | v | t |
| --- | --- | --- |
| odd | r^(k−1) | r^k |
| 2 | 2^k | 2^(k+1)−1 |

Suppose no prime divisor of x other than r is at most v.
Then x has at least k+1 distinct prime factors above v within a ratio
strictly less than t. In particular **(v+1)^(k+1) ≤ x**. There is no
restriction on p,q or the multiplier m. If 3m ≤ a(⌊√x⌋), the count
increases to 2k+1 with (v+1)^(2k+1) ≤ x.
[FiniteRungGap](A211384Track22FiniteRungGap.lean) also gives the
k+1 conclusion if (3m)² ≤ a(⌊√x⌋) and among the prime divisors of x
in (r,v] no two are within a ratio strictly less than r.

The previous interval bound now applies to the base itself.
For s > v the interval [x/s, t x/s] ends strictly below z, and its
quotient is at least Q_r(x/s)^k. The smaller prime deletions together
cost at most Y in the separated case. Use Y² < a(z) in the first
case and Y³ < 3m a(z) in the stronger results.
[FiniteRungGapDescent](A211384Track22FiniteRungGapDescent.lean)
proves the corresponding descent criteria and the stronger results
for all k at once when m has any fixed polynomial bound and z is
sufficiently large.

Also let ρ(x) = 188 + 8 ⌊log₂(⌊log₂ x⌋+1)⌋. Above the depth cutoff
in [FiniteTieTotientGlobal](A211384Track22FiniteTieTotientGlobal.lean)
there is a positive proper divisor i of x with (x/i)^(k+1) < x and

    gcd(multiplier(ri), K_r(x))^(2(ρ(x)−1)(x/i)) > Y.

The proof bounds x/φ(x) by ρ(x) using a finite Euler product.

### Many close primes or long intervals of constant quotients

For a passing binary Peak in the same high-slot case suppose
Q₂(z) Y < 6 Q₂(z−1) and 4·2^k ≤ q. For k,u positive, if every
prime factor of z other than q exceeds q^u, at least 2ku+1 distinct
prime factors above q^u lie within a ratio strictly less than q^u.
See [FiniteSpanGridPowers](A211384Track22FiniteSpanGridPowers.lean).

In the case Q₂(z−1) ≤ Q₂(z) and q > z, let d ≥ 1 with 4d! < z.
Write C = packCeiling(z) and

    L = 2(d+1)(⌊log₂ Q_z(q)⌋+1) C^(⌊log₂ d⌋+2).

When 2d! (w(L+1)+1) ≤ q there is an interval [x,x+w] with
x ≥ 2q and q(z−1) ≤ 2d! x ≤ 2d! (x+w) < qz on which every
Q_i for 1 ≤ i ≤ d is constant. See
[FiniteSquareIntervalsResult](A211384Track22FiniteSquareIntervalsResult.lean).

After FiniteTieParentDescent and the core modules, run

```sh
for suffix in FiniteRungStretch FiniteRungBand FiniteRungBandRoot FiniteRungBandJump FiniteRungBandPeak FiniteRungThin FiniteRungThinJump FiniteRungLeast FiniteRungSize FiniteRungGap FiniteRungGapDescent FiniteSquareMesh FiniteSquareBits FiniteSquareChargeDrop FiniteSquareCostBits FiniteSquareCostMesh FiniteSquareCostResult FiniteSquareIntervals FiniteSquareIntervalsBits FiniteSquareIntervalsSimul FiniteSquareIntervalsResult FiniteSpanGridRise FiniteSpanGridPaid FiniteSpanGridPowers FiniteTieTotient FiniteTieTotientRate FiniteTieTotientSpike FiniteTieTotientDensity FiniteTieTotientDescent FiniteTieTotientWeighted FiniteTieTotientEuler FiniteTieTotientMertens FiniteTieTotientTail FiniteTieTotientBound FiniteTieTotientGlobal
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact denominator from a pair of earlier greedy multipliers

For p,q prime and z positive, suppose both a(pz) and a(qz) equal
their moduli. Put B = a(z) M(pqz). For positive proper divisors i,j
of z define R(i,j) to be the reduced denominator of B/(a(pi)a(qj)).
Then the reduced denominator D of B/(a(pz)a(qz)) is exactly

    D = lcm_{i,j} R(i,j).

See [FiniteCornerExact](A211384Track22FiniteCornerExact.lean).
Write W(i,j) for the lcm of R(u,v) over all u|i and v|j with
(u,v) ≠ (i,j). Then [FiniteCornerIdentity](A211384Track22FiniteCornerIdentity.lean)
gives the exact factorization R(i,j) = W(i,j) F(i,j), where F(i,j)
is the reduced denominator of

    lcm(B, M(pi)a(qj), a(pi)M(qj)) / (a(pi)a(qj)).

In particular F(i,j) divides both greedy multipliers at pi and qj.
For lcm(i,j) = h < z, R(i,j) divides the reduced denominator
of Q_p(qh)/Q_p(h). If all such earlier denominators divide u
and all F(i,j) for lcm(i,j) = z divide b, then

    D divides u b^⌊log₂ z⌋.

Indeed the level of a pair with lcm z is
⌊log₂ i⌋+⌊log₂ j⌋+2−⌊log₂ z⌋, between 1 and ⌊log₂ z⌋.
Moving to a strictly smaller pair under divisibility strictly
decreases this level while the lcm stays z.
See [FiniteCornerCap](A211384Track22FiniteCornerCap.lean).

For a Peak with the passing, one-sided and high-slot assumptions
above, 2D > Y. Suppose 2·2^(10(b⌊log₂ z⌋+d)) ≤ Y. Then either

* at some proper divisor h of z the denominator of Q_p(qh)/Q_p(h)
  has a prime power divisor greater than d, or
* some F(i,j) with lcm(i,j) = z has a prime power divisor greater
  than b. The same power divides D and the two multipliers.
  The complementary divisors z/i and z/j are coprime. Both pi
  and qj satisfy b a(n) ≤ (b+1) a(n−1).

This follows by taking u to be lcm(1,...,d) and using lcm(1,...,b)
as the common multiple for the full pairs.
[FiniteCornerBudget](A211384Track22FiniteCornerBudget.lean) gives
descent when both alternatives are excluded.
[FiniteCornerUniform](A211384Track22FiniteCornerUniform.lean)
allows d = c⌊log₂ z⌋ for fixed b,c and sufficiently large z.
For p = q and composite z the first alternative alone holds
as soon as 2·2^(10d) ≤ Y.

### Further growth restrictions

In the binary drop setting of FiniteSpanGridPowers suppose B ≥ 2
and 24 B⁴ ≤ q. Any set E of odd divisors of z in (1,B²] has at
most 21(⌊log₂ z⌋+1) elements. When 2^k ≤ B², for each fixed c,d
and sufficiently large z,

    c z^d Y^(2|E|+2k) < Q_q(z).

See [FiniteSpanGridRich](A211384Track22FiniteSpanGridRich.lean).
Separately, suppose Prior n holds and Q₃(z) = r with z > 1.
If Q₃(i) ≤ r throughout 1 < i ≤ w and 576 b⁵ z ≤ w < n,
then Q₃(x) = r for every 2(r²+1)z ≤ x < bz by
[FiniteSquarePlateauInterval](A211384Track22FiniteSquarePlateauInterval.lean).

After FiniteRungGapDescent and the core modules, run

```sh
for suffix in FiniteCornerFund FiniteCornerCell FiniteCornerExact FiniteCornerSum FiniteCornerBefore FiniteCornerOld FiniteCornerIdentity FiniteCornerDepth FiniteCornerCap FiniteCornerEscape FiniteCornerFull FiniteCornerLinked FiniteCornerBudget FiniteCornerUniform FiniteSpanGridDensity FiniteSpanGridCap FiniteSpanGridCount FiniteSpanGridLog FiniteSpanGridSmall FiniteSpanGridDivisors FiniteSpanGridRows FiniteSpanGridTotal FiniteSpanGridToll FiniteSpanGridRich FiniteSquarePlateauOrder FiniteSquarePlateauInterval
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two earlier multipliers after removing small powers

Use the notation D, R, F of FiniteCornerExact and let J = slots p q z.
For every b ≥ 3 set L = lcm(1,...,b) and H = 2⌊log₂ z⌋−1. At a
passing one-sided Peak with z ≥ 26 either

* D divides L^H, so J and the top multiplier are both below 2^(10bH), or
* there are proper divisors i,j of z and a prime power above b dividing
  D, F(i,j), the two multipliers and both Q_p(i) and Q_q(j).

The second case also gives p∤z/i and q∤z/j. For p ≠ q neither of pi
and qj divides the other. If h = lcm(i,j) < z, the same prime power
divides the reduced denominator of Q_p(qh)/Q_p(h). For z ≥ 27 and
Y < 2(J+1) the second case is forced whenever 2·2^(10bH) ≤ Y.
See [FiniteCornerSlots](A211384Track22FiniteCornerSlots.lean)
and [FiniteCornerShared](A211384Track22FiniteCornerShared.lean).

For a quantitative version put E(i,j) = F(i,j)/gcd(F(i,j),L).
For every positive V the stronger divisibility statement is

    D divides L^H V ∏_{R(i,j)∤V} E(i,j).

It follows by induction on i+j in
[FiniteCornerRest](A211384Track22FiniteCornerRest.lean).
Assume z ≥ 27, Y < 2(J+1), (2·2^(10bH))^4 ≤ Y, and z ≤ ρ φ(z).
For any k,d ≥ 0 one pair satisfies all of

    ⌊√Y⌋ < E(i,j)^((ρ−1)²(z/i)(z/j)),
    z^(k+1) ≤ (A(p,k)i)^(k+2),
    z^(d+1) ≤ (A(q,d)j)^(d+2).

Here A(p,k) = B^s, B = (2p+1)^(18(k+2)), and s counts the distinct
prime factors of z strictly below B. Whenever A(p,k)^((k+2)(k+1)) < z,
we also get (z/i)^(k+1) < z and z^k < i^(k+1), and likewise for j.
The proof chooses V as the product of two factors each with eighth
power at most Y. The remaining product exceeds ⌊√Y⌋. The weights
φ(i)φ(j) sum to (z−φ(z))² and give the claimed exponent. We may take
ρ = tieRho z. Uniform quotient growth implies the size hypothesis on
Y for every fixed b and sufficiently large z. The two extra cutoffs
involving A remain separate hypotheses for the stronger depth claims.
See [FiniteCornerTallDescent](A211384Track22FiniteCornerTallDescent.lean).

### Faster tripling records

Let G(r,k) = gridFactor r k from
[FiniteSquarePlateauBreak](A211384Track22FiniteSquarePlateauBreak.lean).
If Prior n holds, Q₃(z) = r, z > 1, k ≥ 1, r ≤ 3^k and G(r,k)z < n,
some Q₃(i) with 1 < i ≤ G(r,k)z exceeds r. The factor is independent
of z. Otherwise there is a long interval of equal tripling quotients.
Finite differences force a power of two as the doubling quotient
at an odd prime in that interval. This contradicts divisibility
by 3 and the greedy step at the prime.

Put T(r) = 2 G(r,⌊log₃ r⌋+1)^r. Under Prior n, if p ≥ 3, px ≤ n,
512 T(r) ≤ x and b⁸ ≤ r⁵ then Q_p(x) > b. At a passing one-sided
binary Peak with z ≥ 26, C = ⌊(a(2z)−1)/(2Y)⌋ and C⁸ ≤ r⁵ we
have q < 256 T(r). See
[FiniteSquarePlateauPeak](A211384Track22FiniteSquarePlateauPeak.lean).

For the high-slot binary drop Q₂(z)Y < 6Q₂(z−1), put
U = ⌊log₂ z⌋+1 and W = ⌊log₂ U⌋+6. If q ≥ 24(U^W)^4,
fewer than W odd primes at most U² divide z, and ρ above can
be taken as 228 + 16⌊log₂ W⌋. For the corresponding growth
criterion at each prime divisor of z see
[FiniteSpanGridSurgeDescent](A211384Track22FiniteSpanGridSurgeDescent.lean).

After FiniteSquarePlateauInterval and the core modules, run

```sh
for suffix in FiniteCornerAll FiniteCornerSupply FiniteCornerDouble FiniteCornerShared FiniteCornerSlots FiniteCornerCut FiniteCornerMass FiniteCornerRate FiniteCornerSurplus FiniteCornerRest FiniteSpanGridMedium FiniteSpanGridMertens FiniteSpanGridRatio FiniteSpanGridSlice FiniteSpanGridHidden FiniteSpanGridVisible FiniteSpanGridShadow FiniteSpanGridBudget FiniteSpanGridSurge FiniteSpanGridSurgeDescent FiniteCornerShade FiniteCornerIndependent FiniteCornerSpend FiniteCornerTall FiniteCornerTallDescent FiniteSquareDifference FiniteSquareDifferenceStep FiniteSquareDifferenceRoot FiniteSquarePlateauError FiniteSquarePlateauGrid FiniteSquarePlateauCompare FiniteSquarePlateauSandwich FiniteSquarePlateauShuffle FiniteSquarePlateauTwo FiniteSquarePlateauBreak FiniteSquarePlateauRecord FiniteSquarePlateauGrowth FiniteSquarePlateauRidge FiniteSquarePlateauPeak
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Explicit growth from doubling records

Let B(r) = binaryGridBox r in
[FiniteSquareBinaryRecord](A211384Track22FiniteSquareBinaryRecord.lean).
If Prior n holds and 2B(r) < n, some 1 < d ≤ B(r) has Q₂(d) > r.
A record at z propagates to odd multiples by Prior. In a dyadic
interval at most r² misses are possible on each fixed row of
multiples of z. This gives a common subgrid on which doubling is
exact. As in the tripling argument, a prime then gives a contradiction.

Let k = ⌊log₂ r⌋+1, t = ⌊log₂ k⌋+1 and H(r) = 1+512ktr.
We have B(r) ≤ 2^H(r). Consequently

* if p ≥ 3, px ≤ n and x ≥ 4B(r) then Q_p(x) > r,
* if 0 < x < n then a(x) ≥ (r+1)^max(0,⌊log₂ x⌋−H(r)−1).

Write L = ⌊log₂ x⌋, K = ⌊log₂ L⌋+1 and V = ⌊log₂ K⌋+1.
For K ≥ 128, a(x) ≥ 2^((K−4V−13)L) by
[FiniteSquareBinaryHeightAsymptotic](A211384Track22FiniteSquareBinaryHeightAsymptotic.lean).

At a passing one-sided binary Peak with z ≥ 26 and
C ≥ ⌊(a(2z)−1)/(2Y)⌋ we have q < 2B(C). If q ≥ 5 then
qz ≤ 15B(C²)+5. If q ≥ U = 4C(⌊log₂ C⌋+1)+3 then
qz ≤ U²(2B(C)+1). These estimates follow from
[FiniteSquareBinaryPeak](A211384Track22FiniteSquareBinaryPeak.lean),
[FiniteSquareBinaryPair](A211384Track22FiniteSquareBinaryPair.lean)
and [FiniteSquareBinaryCost](A211384Track22FiniteSquareBinaryCost.lean).

### Four reduced denominators after the top multiplication

For a passing one-sided Peak with z ≥ 26 let m be the top multiplier
and write D(u,v,x) for the reduced denominator of Q_u(vx)/Q_u(x).
Take a common multiple A > 0 of the following earlier denominators

* D(p,q,i) and D(q,p,i) at all positive proper divisors i of z,
* D(r,p,qw) at all z = rsw with r,s > 1.

For b ≥ 3 suppose 2^(10b(2⌊log₂ z⌋−1)) A² m ≤ J.
There are proper divisors i,j of z with coprime complements and
one prime power above b dividing both multipliers at pi and qj
as well as D(p,q,z). For **every** r > 1 dividing z/i and s > 1
dividing z/j, write z = rsw. That same power divides all three of

    D(p,r,qsw),    D(q,s,prw),    D(r,s,pqw).

The height bound above with x = z−1 implies the slot hypothesis
when Y < 2(J+1), A² m ≤ z^d, K ≥ 128 and 4V+15+20b+d ≤ K.
See [FiniteCornerFour](A211384Track22FiniteCornerFour.lean).

The proof first cancels A²m from R(i,j) globally, then charges
only the gcd of the remaining denominator with F(i,j) at each
pair. The factor A² accounts for two earlier ratios when both
indices are exchanged.
A nontrivial denominator excludes equality, but its ratio may
still be greater than one. The exchange alone does not establish
another decrease.

After FiniteSquarePlateauPeak and the core modules, run

```sh
for suffix in FiniteCornerTransfer FiniteCornerRectangle FiniteCornerStrip FiniteCornerKept FiniteCornerLive FiniteSquareBinaryMiss FiniteSquareBinarySelect FiniteSquareBinaryOrder FiniteSquareBinaryInterval FiniteSquareBinaryBracket FiniteSquareBinaryCompare FiniteSquareBinaryNear FiniteSquareBinaryTwo FiniteSquareBinaryBreak FiniteSquareBinaryRecord FiniteSquareBinaryPeak FiniteSquareBinaryPair FiniteSquareBinaryChain FiniteSquareBinaryLadder FiniteSquareBinaryCost FiniteSquareBinaryHeight FiniteSquareBinaryHeightBox FiniteSquareBinaryHeightRate FiniteSquareBinaryHeightAsymptotic FiniteCornerHeight FiniteCornerEdges FiniteCornerFour
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Near halving or a jump greater than eight times the preceding scale

At a passing one-sided Peak with z ≥ 27 put U = Q_p(z), R = Q_p(qz),
X = a(z), Y = a(z−1), J = slots p q z and m = multiplier(pqz).
Let y = Y−1 in general and y = Y for p = 2.
By [FiniteSquareSlotHalf](A211384Track22FiniteSquareSlotHalf.lean)
we have

    8y < X    or    J = m = 1 and U ≤ 2R and 2Ry < U(Y+2).

In the second case, if U ≠ 2R the denominator D of R/U satisfies
y < (Y+2−y)D. For p = 2, any fixed d and sufficiently large z,
suppose X ≤ 8Y and U ≠ 2R. Choose any positive j ≤ (2z)^d a(v)
with 0 < v and v^8 ≤ 2z. Then D/gcd(D,j) has at least three distinct
prime divisors, or at least two with 15 dividing z. See
[FiniteHalfLoss](A211384Track22FiniteHalfLoss.lean).
For general p, the four-denominator conclusion above still holds
when X ≤ 8(Y−1), U ≠ 2R and 4·2^(10b(2⌊log₂ z⌋−1)) A² m ≤ Y,
without a lower bound on J. See
[FiniteHalfCornerFour](A211384Track22FiniteHalfCornerFour.lean).

There are two further bounds on X.

* If 2 ≤ J and 2(J+1) ≤ Y then 2mU²Y < R² X. Thus for every
  positive k with kX ≤ RY we have 2kmU² < R³ by
  [FiniteSquareSlotUniform](A211384Track22FiniteSquareSlotUniform.lean).
* If s+4 ≤ Y and mU(Y+2) ≤ JR(Y+2+s) then
  4U(Y+2)² < (s+3)R X. At least one of v = p,q satisfies
  Q_v(z)Y < (s+3)Q_v(z−1). For p = q we obtain Y³ < (s+3)² X.
  In particular s = 1 forces (Y+2)² < X for arbitrary p,q,J.
  See [FiniteSquareSlotResult](A211384Track22FiniteSquareSlotResult.lean).

### Localizing both sources by the divisor count

For fixed b ≥ 3 and d, sufficiently large z, Y < 2(J+1) and
A² m ≤ z^d with the same A as in FiniteCornerFour, both source
indices can be chosen with

    z/i < (2p+1)^(36⌊log₂ τ(z)⌋),   z/j < (2q+1)^(36⌊log₂ τ(z)⌋).

Here τ counts positive divisors. At fixed p the first bound grows
more slowly than every positive power of z, and similarly for q.
See [FiniteSpanGridFour](A211384Track22FiniteSpanGridFour.lean)
and [FiniteSpanGridTau](A211384Track22FiniteSpanGridTau.lean).

There is also a version for each individual prime power
t^(b+c+k) dividing D with k > 0. If the proper denominators
D(p,q,w), 1 < w < z, w dividing z, have t-exponent at most b
and the earlier denominators D(r,p,qw) for z = rsw, r,s > 1 have
t-exponent at most c, every pair of sources given by SideSource
has coprime complements. Both single exchanges retain t^(c+k)
and the double exchange retains t^k. See
[OriginCornerOrderPeak](A211384Track22OriginCornerOrderPeak.lean).
This requires z composite. A shared denominator can occur in
an increasing quotient, so these conditions leave the descent open.

After FiniteCornerFour and the core modules, run

```sh
for suffix in FiniteSquareSlotSharp FiniteSquareSlotCredit FiniteSquareSlotTangent FiniteSquareSlotProduct FiniteSquareSlotUniform FiniteSquareSlotExact FiniteSquareSlotRisk FiniteSquareSlotHalf FiniteSpanGridOffset FiniteSpanGridPrice FiniteSpanGridLadder FiniteSpanGridTable FiniteSpanGridStairs FiniteSpanGridReserve FiniteSpanGridStrict FiniteSpanGridCorner FiniteSpanGridCornerLimit FiniteSpanGridTau FiniteSpanGridLive FiniteSpanGridFour FiniteSpanGridNarrow FiniteSpanGridNarrowCut FiniteSquareSlotRemainder FiniteSquareSlotLower FiniteSquareSlotRatio FiniteSquareSlotDrop FiniteSquareSlotResult FiniteHalfTrace FiniteHalfLoss FiniteHalfCornerFour
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### An exact test using earlier values at prime deletions

Let p,q be prime, z > 1, and assume all three terms at z,pz,qz
equal their moduli. Write S for the denominator of
a(z) M(pqz)/(a(pz)a(qz)) in lowest terms. Write E for the set
of z/r with r prime dividing z. For i,j,w in E let B(i,j,w)
be the denominator in lowest terms of

    a(z) a(pqw) / (a(pi) a(qj)).

For every positive b the following conditions are equivalent.

* S does not divide b.
* For some i,j in E one prime power failing to divide b divides
  B(i,j,w) for **every** w in E.

See [FiniteCornerWitness](A211384Track22FiniteCornerWitness.lean).
The proof uses the modulus cover to find a single w retaining the
full exponent of the relevant prime in M(pqz). All indices in this
criterion are strictly below pqz.
For the denominator D of Q_p(qz)/Q_p(z), replace b in the second
condition by b m, where m is the multiplier at pqz.

For a one-sided Peak with composite z ≥ 27 it suffices to exclude
the second condition for any positive b ≤ m to get an earlier
composite witness. When X ≤ 8(Y−1), it also suffices to exclude it
for b = m u with u positive odd and 3u ≤ Y−1.
See [FiniteCornerWitnessDescent](A211384Track22FiniteCornerWitnessDescent.lean).

Two exploratory examples illustrate the distinction. For (p,q,z)
= (2,3,232050) all three terms more than double. The maximum
2-adic exponents at the two sides are 19 and 17, against 14 at
the base and 23 at w = z/5 in the third family. The test gives
S = 1. For (5,13,5460) all three terms again more than double,
and S = 4559 survives the top multiplication. The quotient still
increases. These examples use direct integer recurrence calculations
and are separate from the Lean proofs.

### Additional restrictions on the earlier quotients

In the setting of LowRemainder above with s+4 ≤ Y, one of the
two orientations satisfies Q_p(z)Y < (s+3) Q_p(i) for **every**
q(z−1) ≤ i < qz. Also one of v = p,q satisfies

    Y a(vz−1) < (s+3) M(vz).

See [FiniteSquareSlotBlock](A211384Track22FiniteSquareSlotBlock.lean)
and [FiniteSquareSlotJump](A211384Track22FiniteSquareSlotJump.lean).

For a passing binary Peak at z ≥ 27, suppose z < q and z has at
least 4k+1 odd prime factors with multiplicity. If
4(3⌊log₂ z⌋−1) ≤ 2^k+1 then Q₂(d) ≤ Q₂(z)³ for all 1 < d ≤ 2q
by [FiniteTieBoostPrimes](A211384Track22FiniteTieBoostPrimes.lean).

Suppose instead Y < 2(J+1), Q₂(z)Y < 6Q₂(z−1), B > 1 and
24 B^(4 spanGridDepth z) ≤ q. For every z = rx with r prime
and x > 1, choose L with x ≤ L φ(x). There exists a positive
proper divisor i of x with

    Y < gcd(multiplier(ri), K_r(x))^(2(L−1)(x/i)),
    x/i < spanLimit r x 4.

Every odd divisor of x/i at most B is below spanBound r z 4.
See [FiniteSpanGridTightSurge](A211384Track22FiniteSpanGridTightSurge.lean).

After FiniteHalfCornerFour and the core modules, run

```sh
for suffix in FiniteCornerSquareBudget FiniteCornerNetJoint FiniteCornerThirdDebt FiniteCornerThirdClean FiniteCornerThirdExact FiniteSquareSlotInterior FiniteSquareSlotBlock FiniteSquareSlotJump FiniteSpanGridLocalized FiniteSpanGridLocalizedCut FiniteSpanGridPaidSurge FiniteSpanGridTightSurge FiniteTieBoost FiniteTieBoostCost FiniteTieBoostBack FiniteTieBoostChain FiniteTieBoostEnd FiniteTieBoostHalf FiniteTieBoostUniform FiniteTieBoostLength FiniteTieBoostPrimes FiniteCornerPrimeCut FiniteCornerWitness FiniteCornerLossWitness FiniteCornerWitnessDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Comparing both parts of the earlier fractions

Write E/S for a(z) M(pqz) / (a(pz) a(qz)) in lowest terms, with
m = multiplier(pqz) and J = slots p q z. The exact relations are

    J E < S ≤ (J+1) E,    Q_p(qz) < Q_p(z) iff m E < S.

When z,pz,qz all reset, E is the lcm of the reduced numerators of
a(z) a(pqi)/(a(pz) a(qz)) at i = z/r, r prime dividing z.
See [FiniteCornerNumExact](A211384Track22FiniteCornerNumExact.lean).
If any one of these numerators is at least 2^(10b(2⌊log₂ z⌋−1)) A²
then the four-denominator conclusion of FiniteCornerFour holds at
every passing one-sided Peak with z ≥ 27 and the same assumptions
on b and A. No lower bound on J or upper bound on m is needed.
See [FiniteCornerNumFour](A211384Track22FiniteCornerNumFour.lean).

There is also an earlier-term comparison independent of M(pqz).
For each such i, let Aᵢ/Bᵢ be Q_p(qi)/Q_p(i) in lowest terms.
Put δ(x,y) = x/gcd(x,y) and

    cᵢ = gcd(Aᵢ, δ(Q_r(pi) Q_r(qi), Q_r(i))),
    F = lcmᵢ Aᵢ/cᵢ,      D = lcmᵢ Bᵢ.

Use riseRemainder T from
[FiniteCornerRiseTrim](A211384Track22FiniteCornerRiseTrim.lean).
For each i,j it retains only factors of netJoint(i,j) beyond D
that also divide all four ratios of the earlier quotient values
in the indicated orientations. The lcm T of these gcds satisfies

    F divides E,    S divides T D.

In particular if both side terms reset and T D ≤ F then the
quotient cannot decrease. This needs no assumption on a(z), the
earlier quotient increases or the size of the jumps. At a one-sided
Peak with z ≥ 27 composite, T D ≤ F implies a failed proposal and
an earlier composite unit step by
[FiniteCornerRiseSmall](A211384Track22FiniteCornerRiseSmall.lean).

For equal sides take T = 1. If z is composite, every earlier
Aᵢ ≥ Bᵢ at a Peak. Hence a side reset requires

    J < (∏ Aᵢ / lcmᵢ Aᵢ) lcmᵢ cᵢ.

This bounds J by how much of the earlier numerators is repeated
or cancelled. See [FiniteCornerRiseSquare](A211384Track22FiniteCornerRiseSquare.lean).

For the four examples with simultaneous resets found by direct
recurrence evaluation, here are base-two logarithms rounded to
one decimal place. These numerical checks are separate from Lean.

| p | q | z | log₂ F | log₂(T D) |
| --- | --- | --- | --- | --- |
| 2 | 3 | 232050 | 108.2 | 24.7 |
| 5 | 5 | 5460 | 151.8 | 115.7 |
| 5 | 13 | 5460 | 184.5 | 25.9 |
| 13 | 13 | 5460 | 557.9 | 219.9 |

### Binary estimates on a longer interval

At a passing one-sided binary Peak with z ≥ 27 put L = ⌊log₂ z⌋.
If an odd divisor x of z satisfies x ≤ q and has at least 4k+1
prime factors counted with multiplicity, where
2^k ≥ 2+4(4L−1)(L+2), then Q₂(d) ≤ Q₂(z)³ for all
1 < d ≤ 2q(z/x). This includes q ≤ z, by
[FiniteSpanPackCount](A211384Track22FiniteSpanPackCount.lean).

If Y < 2(J+1), Q₂(z) Y < 6 Q₂(z−1), 6 ≤ B and 24 B⁸ ≤ q,
write h for the number of distinct odd primes dividing z at most B,
and t for the number above B. Then h(h−1) ≤ 180t by
[FiniteSpanGridThinChoose](A211384Track22FiniteSpanGridThinChoose.lean).

After FiniteCornerWitnessDescent and the core modules, run

```sh
for suffix in FiniteCornerNumExact FiniteCornerNumFour FiniteCornerRise FiniteCornerRiseSquare FiniteCornerRiseMix FiniteCornerRiseTrim FiniteCornerRiseDescent FiniteCornerRiseSmall FiniteSpanGridThin FiniteSpanGridWidth FiniteSpanGridThinCount FiniteSpanGridThinTail FiniteSpanGridThinBound FiniteSpanGridThinPower FiniteSpanGridThinChoose FiniteSpanPackReach FiniteSpanPackStop FiniteSpanPackPrice FiniteSpanPackBoost FiniteSpanPackCount
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Counting just the surviving denominator primes

Use the notation E, S, J, F, D and T from the preceding comparison.
Let H = gcd(S,D) and V = S/H. When both sides reset, V divides T.
At a Peak with composite z, if k > 0 and kV ≤ J, some nonempty
family L of prime deletions i = z/r satisfies

    k lcm_{i∈L} (Aᵢ/cᵢ) < lcm_{i∈L} gcd(H,Bᵢ).

Choose L minimal. Every i in L has a prime power dividing H and
Bᵢ that divides no other Bⱼ in L. In particular |L| ≤ ω(H).
For each split into nonempty parts the gcd of the two denominator
lcms is strictly smaller than k times the gcd of the two numerator
lcms. These statements follow from
[FiniteCornerRiseCore](A211384Track22FiniteCornerRiseCore.lean),
[FiniteCornerRisePrivate](A211384Track22FiniteCornerRisePrivate.lean)
and [FiniteCornerRiseShared](A211384Track22FiniteCornerRiseShared.lean).
Without restricting to H, at k = 1 the rows in a minimal family
are connected by shared numerator primes by
[FiniteCornerRiseConnected](A211384Track22FiniteCornerRiseConnected.lean).

For the actual reduced denominator W of Q_p(qz)/Q_p(z), if W divides D
the same conclusions hold with H replaced by W and k = 1.
In particular if p = q, a(pz) = M(pz) and W has at most one distinct
prime factor, then for some prime deletion i both

    Aᵢ/cᵢ < gcd(W,Bᵢ),    cᵢ > 1.

[FiniteCornerRiseOne](A211384Track22FiniteCornerRiseOne.lean)
turns absence of such a row into an earlier composite unit step
under the one-sided assumption for composite z ≥ 27.

A direct recurrence scan with p ≤ q, q odd, z ≥ 26 and pqz ≤ 5,400,000
found eight triples with simultaneous resets. All eight satisfied
T D ≤ F. The four additional examples in the same format are

| p | q | z | log₂ F | log₂(T D) |
| --- | --- | --- | --- | --- |
| 7 | 7 | 88740 | 1180.2 | 469.4 |
| 3 | 3 | 232050 | 540.4 | 490.7 |
| 2 | 5 | 232050 | 179.3 | 38.1 |
| 3 | 5 | 232050 | 373.8 | 27.9 |

### Paying for several binary quotient increases

At a binary Peak let h count the divisors i > 1 of z with z/i odd.
For d > 1 with 2d ≤ q, or d = q with z even, we have

    Q₂(d)^h ≤ Q₂(z)^h Q_z(q).

If the base is widest, 4 divides z and z < q, then
Q₂(q)^(2h−2) ≤ (Q₂(z)−1)^(2h−2) Q_z(q).
If also the one-sided test passes at a positive proposal, z ≥ 26,
Q₂(z−1) ≤ Q₂(z) and z^7 ≤ q, then for each positive s satisfying
s(3⌊log₂ z⌋−1) ≤ h−1,

    max(0,Q_z(q−1)−Q_{z−1}(q))^s < Q₂(z).

See [FiniteTieBoostGap](A211384Track22FiniteTieBoostGap.lean).
Independently, for z = rsb with r,s odd, r ≥ 3, 3r < 2s ≤ 4r,
4r ≤ qb and 1 < d ≤ qb/24, one has Q₂(d)² ≤ Q₂(z)³.
If 24rs ≤ q and Q₂(z) Y < 6 Q₂(z−1), then Y² < 36 Q₂(z)
by [FiniteSpanArchPeak](A211384Track22FiniteSpanArchPeak.lean).

After FiniteSpanPackCount and the core modules, run

```sh
for suffix in FiniteCornerRiseInsert FiniteCornerRiseMinimal FiniteCornerRiseSplit FiniteCornerRiseMarks FiniteCornerRiseObstacle FiniteCornerRiseEdge FiniteCornerRiseConnected FiniteTieBoostRepeat FiniteTieBoostMass FiniteTieBoostSharp FiniteTieBoostLocal FiniteTieBoostDouble FiniteTieBoostPair FiniteTieBoostDisjoint FiniteTieBoostTwice FiniteTieBoostGap FiniteTieBoostDescent FiniteSpanArch FiniteSpanArchPair FiniteSpanArchPeak FiniteCornerRiseRetain FiniteCornerRiseCore FiniteCornerRisePrivate FiniteCornerRiseShared FiniteCornerRiseOne
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### An unconditional doubling record and a quantitative growth bound

For H ≥ 10 and 24H ≤ k < 2^H, some d in [2,2^(k+20H+1)] satisfies

    Q₂(d)^(20H+1) > 2^(k−24H).

[FiniteSquareDilationRecord](A211384Track22FiniteSquareDilationRecord.lean)
proves this without assuming Prior. The proof fits a multiple of a
step at t ≡ 9 mod 12 inside a multiple of a step at a prime.
Both a(t−1) and a(t) are even, while the prime step is one.
For bounded quotients this forces a doubling over a short interval
or a definite increase after raising the terms to a fixed power.
Counting the intervals and the missed rational approximations
contradicts a lower bound for the number of primes.

Under Prior n, the same lower bound holds for Q_p(x) whenever
p ≥ 3, px ≤ n and x ≥ 2^(k+20H+3). For 0 < x < n, put
L = ⌊log₂ x⌋ and H = ⌊log₂ L⌋+1. If H ≥ 12, then

    2^(L²) ≤ a(x)^(352H).

See [FiniteSquareDilationHeight](A211384Track22FiniteSquareDilationHeight.lean)
and [FiniteSquareDilationRate](A211384Track22FiniteSquareDilationRate.lean).

### A quartic bound and at least nine distinct prime factors

Let Y = a(z−1), m = multiplier(pqz) and J = slots p q z.
For any Peak with z ≥ 27 and Y < 2(J+1), if

    Q_p(z)Y < b Q_p(z−1),     Q_q(z)Y < c Q_q(z−1),

then Y⁴ < 3mbc a(z). The proof keeps R/U when comparing the product
of the two preceding quotients with the top term. For p = q and
a passing one-sided test at Y+2 one may take b = c = 6 by
[OriginEqualExact](A211384Track22OriginEqualExact.lean).

Under Prior n, if z ≤ n has at least four and at most 2k+4 distinct
prime factors with k ≥ 1, then

    M(z) a(⌊√z⌋) ≤ Y^(k+2).

The proof at the least prime pairs up the deletions, allowing an
initial triple. At most one lower endpoint lies below ⌊√z⌋.
See [FiniteEqualModulus](A211384Track22FiniteEqualModulus.lean).

It follows that a passing one-sided test in the high-slot case above
requires at least nine distinct prime factors of z if 3mbc ≤ a(⌊√z⌋).
For equal sides and at most eight prime factors, counted without
multiplicity, the one-sided assumption gives a failed test and an
earlier composite unit step whenever 108m ≤ a(⌊√z⌋).
This covers every fixed polynomial bound on m for sufficiently large z.
An explicit sufficient condition uses L and H from the growth bound
at x = ⌊√z⌋, with H ≥ 12 and (108m)^(352H) ≤ 2^(L²).
See [FiniteEqualRate](A211384Track22FiniteEqualRate.lean).

### Odd divisors and binary drops

At a binary Peak with z ≥ 27 and Q₂(z)Y < 6 Q₂(z−1), let r,s > 1
be odd divisors of z with 3r < 2s ≤ 4r. For 24B² ≤ q let e be any
nonempty set of odd divisors in [3rs,B] with max/min ≤ 7/5.
Then Y^(|e|+1) < 6^(|e|+1) Q₂(z), so |e|+2 ≤ k whenever k > 0
and 7^k Q₂(z) ≤ Y^k. See [FiniteSpanArchLimit](A211384Track22FiniteSpanArchLimit.lean).

Add the passing one-sided and high-slot conditions. For an odd prime
p dividing z with 2p² ≤ B², 24B⁴ ≤ q and 5^D ≤ B for positive D,
let c count odd divisors d of z with 3(p+1) ≤ 2d < 4p.
If c ≥ 3, more than (c−2)D prime divisors of z exceed B, and a
cluster of at least 2c odd prime factors of ratio less than two
reaches above B. See [FiniteSpanArchCount](A211384Track22FiniteSpanArchCount.lean).

After FiniteCornerRiseOne and the core modules, run

```sh
for suffix in FiniteSpanArchTrim FiniteSpanArchBudget FiniteSpanArchChain FiniteSpanArchDebt FiniteSpanArchBand FiniteSpanArchOuter FiniteSpanArchLimit FiniteSpanArchSum FiniteSpanArchSumBand FiniteSpanArchCopy FiniteSpanArchDivisors FiniteSpanArchPacket FiniteSpanArchTail FiniteSpanArchPeakTail FiniteSpanArchSet FiniteSpanArchCount FiniteSquareDilation FiniteSquareDilationPair FiniteSquareDilationMiss FiniteSquareDilationPrice FiniteSquareDilationBands FiniteSquareDilationQuot FiniteSquareDilationCover FiniteSquareDilationLower FiniteSquareDilationCost FiniteSquareDilationRecord FiniteSquareDilationHeight FiniteSquareDilationRate FiniteEqualPairs FiniteEqualDelete FiniteEqualOdd FiniteEqualTail FiniteEqualModulus FiniteEqualNine FiniteEqualRate
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A small prime with a large uncovered factor

Let (p,q,z) be a Peak with z ≥ 27. Put Y = a(z−1), R = a(⌊√z⌋),
m = multiplier(pqz) and g = ω(z). Suppose the test at Y+2 is
one-sided and passes, and Y < 2(slots(p,q,z)+1). For any side
p ≥ 3 set

    F(r) = a(p(z/r)) / gcd(a(p(z/r)),a(z))     for primes r dividing z.

For any k ≥ 2 with z < (p^k+1)^(k+1), if z^(2b) ≤ R there exists
a prime divisor r ≠ p of z with

    r ≤ p^k,    F(r) > r^b.

In particular k = ⌊√⌊log_p z⌋⌋+2 works. There is no bound on m or g
in this result. For fixed b the growth hypothesis holds for all
sufficiently large z under Prior. With L = ⌊log₂⌊√z⌋⌋ and
H = ⌊log₂ L⌋+1 a sufficient condition is H ≥ 12 and

    (⌊log₂ z⌋+1) · 2b · 352H ≤ L².

See [FiniteFourthEffective](A211384Track22FiniteFourthEffective.lean).
For composite z the absence of such a prime gives a failed test and
an earlier composite unit step under the one-sided and high-slot
hypotheses. This still leaves open how to exclude large F(r).

The proof uses Q_p(z) > Y. If all these F(r) are small their
product is at most z^b. By [FiniteFourthPacket](A211384Track22FiniteFourthPacket.lean)
and [FiniteFourthUniform](A211384Track22FiniteFourthUniform.lean)
there must then be at least k+1 primes dividing z above p^k,
with largest less than p^k times smallest. Their product exceeds z.

There is a complementary count at every k ≥ 0. Let D be any positive
common multiple of the F(r) for r ≠ p, r ≤ p^k. Then

    Q_p(z)^k a(z) R^(g−2) ≤ D^k Y^g.

The product of the prime deletion terms overcounts their lcm by
at least R^(g−2). At the least prime l of z, write z = lx. All
but at most one deletion x/r for r ≠ l reach ⌊√z⌋, and a(x/r)
divides a(x). See [FiniteFourthPayment](A211384Track22FiniteFourthPayment.lean)
and [FiniteFourthEarly](A211384Track22FiniteFourthEarly.lean).
Induction on k in [FiniteFourthConditions](A211384Track22FiniteFourthConditions.lean)
gives

* g ≥ 2k+4 when p = q and 36D ≤ R,
* g ≥ 3k+4 when 3mD ≤ R,
* g ≥ 4k+5 when 3mbcD ≤ R, Q_p(z)Y < b Q_p(z−1)
  and Q_q(z)Y < c Q_q(z−1).

### A two-remainder test for at most eight distinct primes

Keep the same passing, high-slot and one-sided assumptions, now
allowing p = 2. If g ≤ 8, then after possibly interchanging p,q
we have Q_q(z)Y < 6 Q_q(z−1). With P = Q_p(z−1) and K = Q_p(z)
there is an integer u ≥ 2 satisfying

    uR < 20mY,    |Ku−P| R < 72mK.

At 144m ≤ R the second inequality admits at most one integer u.
Either Ku = P or R < 72m K/gcd(K,P).
See [FiniteFourthAlign](A211384Track22FiniteFourthAlign.lean) and
[OriginFourthWindow](A211384Track22OriginFourthWindow.lean).
If both sides have remainder P mod K at distance at least 72mK/R
from both zero and K, this gives descent at a composite base.
[FiniteFourthRate](A211384Track22FiniteFourthRate.lean) also allows
replacing R by the explicit lower bound 2^c for c·352H ≤ L², H ≥ 12.

### Further restrictions on binary peaks

For p = 2 suppose 6 Q_q(z−1) ≤ Q_q(z)Y and g+2 ≤ 2⌊log₂(q+1)⌋.
Under the same passing, high-slot and one-sided assumptions, for
sufficiently large z and any fixed B,d some prime r dividing z
below q has a(q(z/r))/gcd(a(q(z/r)),a(z)) > Bz^d.
See [FiniteSpanRiseFinal](A211384Track22FiniteSpanRiseFinal.lean).

For q ≥ z⁷ the passing one-sided test alone forces a proper
divisor i > 1 of z with Q_i(q−1) < Q_i(q). The increase is
divisible by M(i) and Q_i(q)/gcd(Q_i(q),Q_i(q−1)) divides
multiplier(qi) multiplier(i). See [FiniteTieBoostOrigin](A211384Track22FiniteTieBoostOrigin.lean).

[FiniteSquareDilationDescent](A211384Track22FiniteSquareDilationDescent.lean)
gives an explicit size test for Q₂(z) ≤ B. In its range, passing
a one-sided test forces some x < qz with x² ≥ qz and Q₂(x) ≤ Q₂(z).
There is a y ≤ x with B a(y−1) < a(y) = M(y), Q₂(y) ≤ B^16 and
at least three distinct prime factors. For every pair of odd
divisors r < s of y, 2r < s. Either x−y ≤ 3 or one of the four
integers in [x−2,x+1] is (y+1)² or (y+2)².

After FiniteEqualRate and the core modules, run

```sh
for suffix in FiniteSquareDilationSpacing FiniteSquareDilationDivisor FiniteSquareDilationShift FiniteSquareDilationDirect FiniteFourthAlign FiniteFourthDescent FiniteFourthRate FiniteSquareDilationCostPair FiniteSquareDilationCostEven FiniteSquareDilationDistinct FiniteSquareDilationLow FiniteSquareDilationSplit FiniteSquareDilationSparse FiniteSquareDilationTwin FiniteSquareDilationTitle FiniteTieBoostVariation FiniteTieBoostCarry FiniteTieBoostLift FiniteTieBoostColumns FiniteTieBoostFirst FiniteTieBoostFresh FiniteTieBoostOrigin FiniteTieBoostGreedy FiniteTieBoostOutcome FiniteFourthCost FiniteFourthPayment FiniteFourthRepeat FiniteFourthTally FiniteFourthMany FiniteSquareDilationNested FiniteSquareDilationProper FiniteSquareDilationEither FiniteSquareDilationPeak FiniteSquareDilationDescent FiniteFourthCount FiniteFourthEarly FiniteSpanRiseEndpoint FiniteSpanRiseRoots FiniteSpanRiseCount FiniteSpanRiseAll FiniteSpanRiseRatio FiniteSpanRiseLeast FiniteSpanRiseJoint FiniteSpanRiseFront FiniteSpanRiseWidth FiniteSpanRiseFrontCost FiniteSpanRiseTrade FiniteSpanRiseSplit FiniteSpanRiseDepth FiniteSpanRiseCluster FiniteSpanRiseCut FiniteSpanRisePriced FiniteSpanRiseBudget FiniteSpanRiseLCM FiniteSpanRiseResidual FiniteSpanRiseEither FiniteSpanRiseDescent FiniteSpanRiseSingle FiniteSpanRisePolynomial FiniteSpanRiseFull FiniteSpanRiseFinal FiniteFourthCharge FiniteFourthConditions FiniteFourthException FiniteFourthSource FiniteFourthPacket FiniteFourthUniform FiniteFourthEffective
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A fixed power of z at one small prime

Under the passing, one-sided, high-slot hypotheses of
FiniteFourthEffective with p ≥ 3 and H ≥ 12 there is a prime r
dividing z with

    r ≠ p,    r ≤ p^(⌊√⌊log_p z⌋⌋+2),    F(r)^25344 > z.

This holds regardless of the multiplier or the number of prime
factors. It gives an earlier composite unit step if z is composite
and every such r satisfies F(r)^25344 ≤ z.
See [FiniteFourthGlobalDescent](A211384Track22FiniteFourthGlobalDescent.lean).

Indeed H ω(z) ≤ 12L by splitting at 2^⌊H/2⌋ and using that the
product of the larger primes divides z. Since z < 2^(3L), the
growth estimate 2^(L²) ≤ R^(352H) gives

    z^(2ω(z)) ≤ R^25344.

If each F(r)^25344 ≤ z for the indicated primes, their product D
satisfies D² ≤ R. The same large-prime cluster argument then gives
a product exceeding z. This leaves the case with an exceptional
factor above that threshold open.

After FiniteFourthEffective and the core modules, run

```sh
for suffix in FiniteFourthLog FiniteFourthGlobal FiniteFourthGlobalDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### One prime meeting both size tests

If H ≥ 12 and z^(4b) ≤ R, a single prime r ≠ p dividing z with
r ≤ p^(⌊√⌊log_p z⌋⌋+2) satisfies

    r^b < F(r),    z < F(r)^50688

under the same passing, high-slot and one-sided hypotheses with
p ≥ 3. Split the product of the F(r) at the first inequality.
The part where it fails is at most z^b. If every remaining factor
fails the second, their product C satisfies C^4 ≤ R by the prime
count estimate. The whole product again has square at most R.
See [FiniteFourthJoint](A211384Track22FiniteFourthJoint.lean).

After FiniteFourthGlobalDescent and the core modules, run

```sh
for suffix in FiniteFourthJoint
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Tracing a large factor to two greedy multipliers

Put Y = a(z−1), S = requirement(p,q,z) and F_p(r) = a(p(z/r))
divided by its gcd with a(z). Suppose the test at Y+2 is one-sided
and passes at a Peak, with Y < 2(slots+1). Fix b ≥ 3 and d ≥ 0.
For all sufficiently large z there exist proper positive divisors
i,j of z and a prime power w > b dividing both greedy multipliers
at pi and qj. In particular

    b a(pi) ≤ (b+1) a(pi−1),    b a(qj) ≤ (b+1) a(qj−1).

Write I_p for the primes r dividing z other than p with
r ≤ p^(4 rootIndex(p,z)+1). For any positive c bounded by a fixed
polynomial in z, choose the pair so w divides S/gcd(S,c). For
r in I_p and s in I_q let V(r,s) be the reduced denominator of

    c a(z) M(pqz) / (a(p(z/r)) a(q(z/s))).

For **every** prime r dividing z/i and s dividing z/j the same
pair satisfies r ∈ I_p, s ∈ I_q and w divides V(r,s). With
R(r) the lcm in s, and C(s) the lcm in r, one has

    r^d < R(r),  s^d < C(s),  z < min(R(r),C(s))^202752,
    rs < V(r,s)^202752.

The row lcm divides F_p(r)/gcd(F_p(r),c) and likewise for the
column. If lcm(i,j) < z then w also divides the denominator of
c Q_p(q lcm(i,j))/Q_p(lcm(i,j)). See
[FiniteJointLossOrigin](A211384Track22FiniteJointLossOrigin.lean).

For odd p,q a related choice in
[FiniteGreedyOriginUniform](A211384Track22FiniteGreedyOriginUniform.lean)
puts w in either the actual denominator of Q_p(qz)/Q_p(z) or the
greedy multiplier at pqz. It forces F_p(r)^101376 > z and F_p(r) > r^d
on the first complement and the same tests on the second. These
alternatives leave open which one occurs.

Whenever the denominator of a(z) M(pqz)/(a(pi) a(qj)) exceeds one,
for i,j dividing z, j dividing v, z = rv, r,v > 1 and either p or r odd,

    Q_p(v) ≤ Q_p(qv) < Q_p(z),    Q_p(v) + F_p(r) ≤ Q_p(z).

Here r may be composite. See [CofaceInterval](A211384Track22CofaceInterval.lean).
The same conclusion with the sides interchanged applies for i dividing v.

### Returning to smaller jumps

For bounded p ≤ q and all sufficiently large composite z, assume
only a Peak, a one-sided test at Y+2 and M(z) ≤ 8Y. If no prime
r ≠ q dividing z with r ≤ q^rootIndex(q,z) has both F_q(r) > r^d
and F_q(r)^50688 > z, there is an earlier composite unit step.
See [FiniteReturnDescent](A211384Track22FiniteReturnDescent.lean).
This removes the slot hypothesis in this range. It does not yet
exclude the exceptional factors.

After FiniteFourthJoint and the core modules, run

```sh
for suffix in FiniteJointLossFar FiniteJointLossCells FiniteJointLossCore FiniteJointLossNet FiniteJointLossPayment FiniteJointLossPair FiniteJointLossResult FiniteJointLossWeak FiniteJointLossStrong FiniteGreedyOriginChain FiniteGreedyOriginTail FiniteGreedyOriginEscape FiniteGreedyOriginBlock FiniteGreedyOriginJoint FiniteGreedyOriginFourth FiniteGreedyOriginGrant FiniteGreedyOriginSplit FiniteGreedyOriginStep FiniteGreedyOriginDouble FiniteGreedyOriginRecovery FiniteJointLossExtra FiniteJointLossGrid FiniteJointLossComplete FiniteJointLossBound FiniteJointLossOrigin FiniteReturnReserve FiniteReturnPaid FiniteReturnJump FiniteReturnFace FiniteGreedyOriginRoute FiniteGreedyOriginThird FiniteGreedyOriginScreen FiniteGreedyOriginStrong FiniteGreedyOriginFee FiniteGreedyOriginPrimes FiniteGreedyOriginUniform FiniteReturnRoots FiniteReturnSource FiniteReturnDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact cancellation at the next greedy step

For a proper positive divisor i = z/r put δ(x,y) = x/gcd(x,y) and

    F = δ(a(pi),a(z)),      B = δ(a(z),a(pi)),
    A(i) = δ(δ(Q_q(pi), B), Q_p(z)/F).

Then A(i) = δ(Q_q(pi),Q_r(pi)). In particular A(i) divides
K_q(pz) = M(pqz)/a(pz). If z,pz,qz all reset, the lcm of A(i)
over prime deletions equals K_q(pz). See
[CofaceOverlap](A211384Track22CofaceOverlap.lean) and
[FiniteCofacePitch](A211384Track22FiniteCofacePitch.lean).

At any Peak with Y = a(z−1), J = slots and m = multiplier(pqz)
one has max(J,m) A(i) < Q_q(z). When Y < 2(J+1) this gives

    (Y−1) A(i) < 2 Q_q(z).

If a common pair supplying a nontrivial denominator lies below i
on both sides under divisibility, i > 1, and either p or r is odd,
then 2F ≤ Q_p(z) and Q_p(i) < Q_p(qi) < Q_p(z). See
[FiniteCofaceCut](A211384Track22FiniteCofaceCut.lean) and
[CofaceScale](A211384Track22CofaceScale.lean).

### A growing common power and an isolated quotient

Take a Peak at sufficiently large z where Y < 2(J+1) and the
one-sided test passes at Y+2. For fixed positive k,d with
2 max(p,q)+1 ≤ 2^k, the earlier multipliers at pi and qj for
some proper positive divisors i,j of z must share a prime power
above d⌊log₂ z⌋. With L = ⌊log₂(z−1)⌋ and H = ⌊log₂ L⌋+1, these
divisors satisfy

    (Ω(z/i)+Ω(z/j)) H² ≤ 10000 k L,

where Ω counts primes with multiplicity. The absence of such a
pair gives descent at composite z. See
[FiniteJointLossDescent](A211384Track22FiniteJointLossDescent.lean).

Let D be the denominator of Q_p(qz)/Q_p(z) in lowest terms.
For any fixed b ≥ 3, with no bound on either side or m, either

* a prime power above b divides D and two earlier multipliers,
  and also divides the denominator at an earlier strict quotient
  increase or at every exchange in OriginEdges, or
* D ≤ z^(60b) and the top quotient ratio is the only reduced
  fraction with positive denominator at most z^(60b) in

      (a(pqz−1)/V, (a(pqz−1)+M(pqz))/V],  V = Q_p(z) a(qz).

See [FiniteGreedyOriginEventual](A211384Track22FiniteGreedyOriginEventual.lean).
In particular J < (J+1−m)D. If J+1−m is bounded by a fixed polynomial,
the common power can be forced into D together with the restrictions
of JointSupply by
[FiniteGreedyOriginUnused](A211384Track22FiniteGreedyOriginUnused.lean).

### Uniform growth with a variable multiplier

For p ≥ 3 and z ≥ 12, let h = ⌊log₂⌊log₂ z⌋⌋+1 ≥ 12. Under
Prior n with pz ≤ n we have z^⌊log₂ p⌋ < Q_p(z)^(120h+6).
Hence if p is prime, p ≥ 2^(b(120h+6)) and a(pz) = M(pz), some
prime r dividing z other than p has F_p(r) > r^b. See
[FiniteReturnAll](A211384Track22FiniteReturnAll.lean). At any
passing one-sided Peak with z ≥ 27, p ≥ 3 and q ≥ p² z^10,
[FiniteReturnPolynomial](A211384Track22FiniteReturnPolynomial.lean)
also gives Q_p(z) < Q_p(z−1) and 2 Q_p(qz) < Q_p(z−1).

After FiniteReturnDescent and the core modules, run

```sh
for suffix in FiniteGreedyOriginChoice FiniteGreedyOriginPlate FiniteGreedyOriginDeficit FiniteGreedyOriginEqual FiniteGreedyOriginReserve FiniteGreedyOriginRoom FiniteGreedyOriginNormalized FiniteGreedyOriginAlternatives FiniteGreedyOriginUnused FiniteGreedyOriginDistance FiniteGreedyOriginMultiple FiniteReturnCeiling FiniteReturnOdd FiniteReturnHeight FiniteReturnPolynomial FiniteJointLossTiny FiniteJointLossLength FiniteJointLossWidth FiniteJointLossDepth FiniteJointLossRoute FiniteJointLossSavings FiniteJointLossSurge FiniteJointLossUsual FiniteJointLossDescent FiniteGreedyOriginEffective FiniteGreedyOriginInterval FiniteGreedyOriginIsolate FiniteGreedyOriginUnique FiniteGreedyOriginTri FiniteGreedyOriginRise FiniteGreedyOriginAlloc FiniteGreedyOriginShared FiniteGreedyOriginTransfer FiniteGreedyOriginTriad FiniteGreedyOriginEventual FiniteReturnGrowth FiniteReturnAll FiniteCofacePitch FiniteCofaceCut
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A product test for the greedy recurrence

Order the positive proper divisors i of z by size. Let A be the
lcm of a(z) and all a(pj) with j earlier in that order. Let B be
the lcm of a(qz) and the corresponding a(pqj). Write R = B/A and
δ(x,y) = x/gcd(x,y). At step i set

    D_i = gcd(δ(a(pi), A), R),    C_i = δ(a(pqi), lcm(a(pi), B)).

Then D_i divides multiplier(pi), C_i divides multiplier(pqi),
and R_next D_i = R C_i. For prime p,q and z > 1, if z,pz,qz
all reset to their moduli, the products D and C satisfy

    Q_q(z) C = K_q(pz) D,    J C < D ≤ (J+1) C.

The denominator S = requirement(p,q,z) equals δ(D,C), and
Q_q(pz) < Q_q(z) iff m C < D, where m = multiplier(pqz).
For a one-sided Peak at composite z ≥ 27, D ≤ m C forces an
earlier composite witness. When Y = a(z−1) < 2(J+1), so does
2D + C ≤ Y C. See [FiniteCofaceBalance](A211384Track22FiniteCofaceBalance.lean)
and [FiniteCofaceDescent](A211384Track22FiniteCofaceDescent.lean).

### A common prime with no upper bound on q

For fixed positive k,d and fixed u,m, take a sufficiently large
passing one-sided Peak with Y < 2(J+1) and 2p+1 ≤ 2^k. Let
L = ⌊log₂(z−1)⌋ and H = ⌊log₂ L⌋+1. For any 0 < c ≤ d z^m,
one prime t supplies powers above LH/(200000000 k) and L/(30000 H)
in the multipliers at pi and qj respectively, where i,j are
proper divisors of z and Ω(z/i) H² ≤ 10000 k L. A power of t
above L²/(500000 H) also divides the top multiplier or the
denominator of the actual quotient decrease. The latter case
forces an earlier strict rise or a restriction on every exchange.
The simultaneous divisibilities for the residual cells and rows
are in [FiniteJointLossUnlimited](A211384Track22FiniteJointLossUnlimited.lean).

The selected powers can be taken from one of three cases, with
product P satisfying Y < P^768, each power above L²/(500000 H).
For any fixed positive b, either more than L/(540672 b H) primes
are selected or some selected power exceeds z^b. Failure of this
necessary condition gives descent for composite z. See
[FiniteJointLossGrowing](A211384Track22FiniteJointLossGrowing.lean).

After FiniteCofaceCut and the core modules, run

```sh
for suffix in FiniteJointLossValue FiniteJointLossLift FiniteJointLossSlope FiniteJointLossWitness FiniteJointLossSelect FiniteJointLossDual FiniteJointLossFree FiniteJointLossUnrestricted FiniteJointLossRow FiniteJointLossTax FiniteJointLossPrice FiniteJointLossMarked FiniteJointLossEnvelope FiniteJointLossAll FiniteJointLossEscalate FiniteJointLossPrincipal FiniteJointLossPaymentHigh FiniteJointLossObstruction FiniteJointLossUnlimited FiniteJointLossCarry FiniteJointLossEligible FiniteJointLossMass FiniteJointLossMassive FiniteJointLossQuarter FiniteJointLossSplit FiniteJointLossPlaces FiniteJointLossReserve FiniteJointLossCount FiniteJointLossGrowing FiniteCofaceExact FiniteCofacePrefix FiniteCofaceCharge FiniteCofaceRatio FiniteCofaceTransition FiniteCofaceFlow FiniteCofaceRate FiniteCofaceNet FiniteCofaceLast FiniteCofaceBalance FiniteCofaceGreedy FiniteCofaceDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Factoring the denominator without counting any contribution twice

Let p,q be prime, z > 1, X = a(z), δ(u,v) = u/gcd(u,v).
Run through the positive proper divisors i of z in increasing order.
Let A_i be the lcm of δ(a(ph),X) for earlier divisors h, and
u_i = δ(a(pi),X A_i). Use B_j,v_j on the q side. For b > 0 put

    c = b M(pqz)/X,    c_ij = δ(c,A_i B_j),
    W_ij = δ(δ(u_i,δ(c_ij,v_j)),δ(u_i,c_ij)).

Assume z,pz,qz reset to their moduli. Then

    ∏_i ∏_j W_ij = δ(requirement(p,q,z),b).

Taking b = multiplier(pqz) gives the reduced denominator of
Q_p(qz)/Q_p(z). Each W_ij divides both multiplier(pi) and
multiplier(qj). If i < h and j < k, then W_ij and W_hk are
coprime. See [FiniteCofaceProduct](A211384Track22FiniteCofaceProduct.lean),
[FiniteCofaceRaw](A211384Track22FiniteCofaceRaw.lean) and
[FiniteCofaceOrder](A211384Track22FiniteCofaceOrder.lean).

For any x,y dividing z, the product over any sets of rows i dividing
x and columns j dividing y divides the reduced denominator of

    b X M(pqz) / (a(px) a(qy)).

In particular when x = y < z the whole product divides the reduced
denominator of b Q_p(qx)/Q_p(x). This last restriction needs no
resets. See [FiniteCofaceTogether](A211384Track22FiniteCofaceTogether.lean).

### Prime powers at a largest base and the cost of sparse support

Among Peaks at the same product, take one with largest base z.
Suppose p ≤ q, z ≥ 27 composite and the test at Y+2 is one-sided.
If Q_p(z) is a prime power and either Y < 6(J+1) or both
X ≤ 8(Y−1) and Q_p(z) ≠ 2 Q_p(qz), there is an earlier composite
unit step. See [FiniteReturnWidest](A211384Track22FiniteReturnWidest.lean).

For a Peak at composite z ≥ 27 with a(pz) = M(pz), suppose every
prime r other than p dividing z exceeds p^k, using 2^(k+1)−1
instead for p = 2 and k ≠ 1. For any s dividing Q_p(z) supported
on at most d primes,

    s^k a(⌊√z⌋)^(d−1) ≤ Y^d

with natural subtraction. For p = q and k > 0, one-sidedness and
Y < 2(J+1), at most 2k distinct primes in Q_p(z) therefore suffice
for descent. See [FiniteReturnBound](A211384Track22FiniteReturnBound.lean)
and [FiniteReturnDiagonal](A211384Track22FiniteReturnDiagonal.lean).

### Common factors of the earlier multipliers

Let I_p be the lcm of multiplier(pi) over proper divisors i of z
with p not dividing z/i. Let T be the gcd of requirement(p,q,z)
and lcm(multiplier(pqz),lossDiv(p,q,z)). For fixed positive k with
2p+1 ≤ 2^k and sufficiently large z, a passing one-sided Peak with
Y < 2(J+1) satisfies, with H = ⌊log₂⌊log₂(z−1)⌋⌋+1,

    z^H < gcd(I_p,T)^(675907584 k),
    z < gcd(I_p,I_q,T)^(675907584 k H).

Failure of either gives descent for composite z. See
[FiniteJointLossLinks](A211384Track22FiniteJointLossLinks.lean).

After FiniteCofaceDescent and the core modules, run

```sh
for suffix in FiniteReturnWidest FiniteReturnSupport FiniteReturnWeight FiniteReturnBound FiniteReturnPrincipal FiniteReturnCases FiniteReturnDiagonal FiniteReturnMargin FiniteReturnWindow FiniteJointLossEighth FiniteJointLossSurplus FiniteJointLossAmplify FiniteJointLossMagnitude FiniteJointLossPlenty FiniteJointLossAllocation FiniteJointLossPrecise FiniteJointLossEntire FiniteJointLossProduct FiniteJointLossCommon FiniteJointLossDilation FiniteJointLossAmplified FiniteJointLossLinks FiniteCofacePart FiniteCofacePieces FiniteCofaceCell FiniteCofaceOrder FiniteCofaceRow FiniteCofaceGrid FiniteCofaceProduct FiniteCofaceRaw FiniteCofaceMerge FiniteCofaceSubset FiniteCofaceRestrict FiniteCofaceSubprod FiniteCofaceRectangle FiniteCofaceRecover FiniteCofaceTogether
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact prime exponents at the first contributing steps

Use S = requirement(p,q,z), δ(u,v) = u/gcd(u,v), and put

    T_p(i) = Q_p(z)/δ(a(pi),a(z)).

At i = z/r this is Q_p(z)/F_p(r). For b > 0 and i,j dividing z,
the reduced denominator of b a(z) M(pqz)/(a(pi) a(qj)) is exactly

    δ(δ(S,b), T_p(i) T_q(j)).

See [FiniteCofaceThreshold](A211384Track22FiniteCofaceThreshold.lean).
At a Peak and any z = ri with r,i > 1 we also have

    J gcd(Q_p(i),Q_r(i)) < T_p(i) gcd(Q_p(qi),Q_r(qi)).

For a prime t write e for its exponent in S. Assuming the three
resets, for each 0 ≤ n < e let i(n) be the least proper divisor i
of z with v_t(T_p(i)) ≤ n. Define j(k) similarly for q. Then
i(n) and j(k) are nonincreasing. A run of length m at the same i
requires t^m dividing multiplier(pi). For the paired list

    (i(n), j(e−1−n)),   0 ≤ n < e,

m consecutive repetitions require t^m dividing the corresponding
W_ij at b = 1. Thus t^m divides both multipliers, cornerJoint(i,j),
and lossDiv(p,q,v) at every common multiple v of i,j properly
dividing z. See [FiniteCofaceRepeat](A211384Track22FiniteCofaceRepeat.lean)
and [FiniteCofaceBlock](A211384Track22FiniteCofaceBlock.lean).
At one-sided Peaks with composite z ≥ 27 absence of a required pair
gives descent by [FiniteCofaceRouteDescent](A211384Track22FiniteCofaceRouteDescent.lean).

At equal sides, off-diagonal contributions multiply to a square
and the diagonal contributions are pairwise coprime. For 2n < e,
t^(e−2n) divides lossDiv(p,p,i(n)) and t divides multiplier(p i(n)).
See [FiniteCofaceDiagonal](A211384Track22FiniteCofaceDiagonal.lean)
and [FiniteCofaceTrace](A211384Track22FiniteCofaceTrace.lean).

### Bounds independent of both side primes

Write V = gcd(I_p,I_q,T) as in the common factor test above,
h = max(2,Ω(z)−min(v_p(z),v_q(z))) and L = ⌊log₂(z−1)⌋.
For any passing one-sided Peak with z ≥ 27,

    S divides V^h,    J < V^h,    2 ≤ V.

If H = ⌊log₂ L⌋+1 ≥ 72 and Y < 16S, then

    z < V^(1408 H),     z^L < V^(704(h+4)H).

When every exponent in z is at most k, also z < V^(26752 k).
The size condition holds for Y < 2(J+1) and for X ≤ 8(Y−1)
with Q_p(z) ≠ 2 Q_p(qz). See
[FiniteJointLossPowers](A211384Track22FiniteJointLossPowers.lean).

Under Y < 2(J+1), for all sufficiently large composite bases,
a passing one-sided Peak needs a nonempty family of prime deletions
with distinct primes assigned to its rows. Each assigned prime has
a power above L/(1000000 H) in both of two earlier greedy multipliers.
For p = q each row also has a different prime with a power above
⌊√⌊L/1000000⌋⌋ in the earlier rise numerator and either its
cancellation factor or the retained numerator at another row.
See [FiniteGreedyOriginRates](A211384Track22FiniteGreedyOriginRates.lean)
and [FiniteGreedyOriginDual](A211384Track22FiniteGreedyOriginDual.lean).

After FiniteCofaceTogether and the core modules, run

```sh
for suffix in FiniteJointLossMixed FiniteJointLossModerate FiniteJointLossTransit FiniteJointLossBroad FiniteJointLossBulk FiniteJointLossDistance FiniteJointLossHalf FiniteJointLossLevels FiniteJointLossRun FiniteJointLossStages FiniteJointLossPrior FiniteJointLossAxes FiniteJointLossPowers FiniteGreedyOriginRow FiniteGreedyOriginFloor FiniteGreedyOriginComplete FiniteGreedyOriginFamily FiniteGreedyOriginBid FiniteGreedyOriginShield FiniteGreedyOriginLocal FiniteGreedyOriginPrime FiniteGreedyOriginWitness FiniteGreedyOriginPrivate FiniteGreedyOriginIndependence FiniteGreedyOriginSize FiniteGreedyOriginGain FiniteGreedyOriginFilter FiniteGreedyOriginLabels FiniteGreedyOriginRates FiniteGreedyOriginSecond FiniteGreedyOriginDual FiniteCofaceDiagonal FiniteCofaceTrim FiniteCofaceThreshold FiniteCofaceParity FiniteCofaceMid FiniteCofaceOddTrace FiniteCofaceTrace FiniteCofaceMarker FiniteCofaceRepeat FiniteCofaceMatch FiniteCofaceCrossCount FiniteCofaceBlock FiniteCofacePrice FiniteCofaceRoute FiniteCofaceRouteDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two prime deletions and the earlier greedy steps

Let r,s be prime, x positive, z = rsx and L = lcm(a(rx),a(sx)).
Start at L and adjoin a(rsi) by lcm in increasing order of positive
proper divisors i of x. Each growth factor divides multiplier(rsi)
and the final lcm equals M(z), even if none of the terms reset. Thus

    C = M(z)/L divides B = ∏_{i|x, i<x} multiplier(rsi).

For 3 ≤ r ≤ s ≤ x let D = x+⌊2x/(r−2)⌋+1, G = gcd(Q_r(x),Q_s(x)).
Under Prior through z and M(z) > Y², the earlier product comparison
at (r−2)(s−2)D < z yields

    Y G a(x) < C a(D) ≤ B a(D).

Thus if 2B ≤ Y G then some j in (x,D] has M(j) > ⌊a(x)/(D−x)⌋.
This test applies to passing one-sided Peaks at composite z ≥ 27
with Y < 2(J+1). See [CofaceSurge](A211384Track22CofaceSurge.lean)
and [FiniteCofacePairHigh](A211384Track22FiniteCofacePairHigh.lean).

### Earlier increases and the number of prime factors

At any passing one-sided Peak at z ≥ 27 and for each prime t dividing
S, either t divides lossDiv at a strictly increasing earlier quotient
comparison at a proper divisor of pqz, or p ≠ q and there are proper
divisors i,j of z with lcm(i,j) = z, v_t(a(pi)) = v_t(a(pz)),
v_t(a(qj)) = v_t(a(qz)) and v_t(cornerRaw(i,j)) = v_t(S).
See [FiniteJointLossOriginForced](A211384Track22FiniteJointLossOriginForced.lean).

If z is composite and Y < 2(J+1), then a(z) has at least five
distinct prime factors. Indeed four prime deletions covering M(z)
would have to be exactly 2,3,5,7. But 210 dividing z puts both
a(6) and a(35) in a(z), already giving five primes.
See [FiniteReturnValue](A211384Track22FiniteReturnValue.lean).

For fixed k > 0 with 2 max(p,q)+1 ≤ 2^k and sufficiently large
composite z under the same hypotheses, fix a positive c bounded
by a fixed power of z. Put D₀ = c jointDepthCost(p,z) jointDepthCost(q,z).
For every s ≥ 0 one of the following holds.

* More than s pairwise incomparable proper divisors u of z satisfy
  a(pu) ∤ a(z) and multiplier(pu) > ⌊jointBits(z)²/(20000000000 k)⌋.
* Some prime r ≠ p dividing z satisfies r < (2p+1)^(8s)
  and δ(F_p(r),D₀)^(8s) > Y.

See [FiniteGreedyOriginNarrow](A211384Track22FiniteGreedyOriginNarrow.lean).

After FiniteCofaceRouteDescent and the core modules, run

```sh
for suffix in FiniteJointLossWalk FiniteJointLossStart FiniteJointLossCharge FiniteJointLossVal FiniteJointLossMatrix FiniteJointLossMonotone FiniteJointLossSilence FiniteJointLossFusion FiniteJointLossDominate FiniteJointLossMaximum FiniteJointLossOriginForced FiniteReturnList FiniteReturnLeast FiniteReturnTriple FiniteReturnSupportCost FiniteReturnResidual FiniteReturnCore FiniteReturnSlice FiniteReturnFourRows FiniteReturnValue FiniteGreedyOriginShort FiniteGreedyOriginRestricted FiniteGreedyOriginDiagonal FiniteGreedyOriginAnchor FiniteGreedyOriginApart FiniteGreedyOriginExclusive FiniteGreedyOriginAntichain FiniteGreedyOriginBalance FiniteGreedyOriginSelected FiniteGreedyOriginIncomparable FiniteGreedyOriginTerm FiniteGreedyOriginWidth FiniteGreedyOriginScale FiniteGreedyOriginNarrow FiniteCofacePairInput FiniteCofacePairEnd FiniteCofacePairCharges FiniteCofacePairHigh
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Testing the part of a quotient outside one exceptional factor

At a passing one-sided Peak with z ≥ 27 and Y < 2(J+1), at least one
side p satisfies Y a(pz−1) < 7 M(pz). Fix such a side. Write z = rx
for a prime r and x > 1. Put G = gcd(Q_p(x),Q_r(x)) and

    T = Q_p(z)/F_p(r),
    B = ∏ multiplier(pi),

where i ranges over positive proper divisors of z such that
a(pi) does not divide lcm(a(px),a(z)). Each i retains every power
of r dividing z, and T divides B. For every k ≥ 0,

    (Y G)^(k+1) a(x) < (7T)^(k+1) a(pz−1)    if 3^(k+1) < pr.

For odd r ≠ p, the sharper bounds are

    Y G < 7T Q₂(x),
    Y^k G^(k+1) a(x) < (7T)^(k+1)             if 2^(k+2)−2 < r.

The latter uses multiples 1,3,7,... of x with no skipped interval
after the final doubling. See [CofaceBinaryIter](A211384Track22CofaceBinaryIter.lean)
and [FiniteCofaceTallPower](A211384Track22FiniteCofaceTallPower.lean).

For r = 2 and p ≥ 5 suppose multiplier(px) ≥ 2. If
7·2^(p−2) T ≤ G a(x), some d in the last p−3 positions strictly
before px satisfies a(d) = M(d) > 2a(d−1). More precisely, d is
above the last multiple of p−2 strictly below px. If an odd u
with p/2 ≤ u < p divides px−1 then already 14T > G a(x).
At p = 5 the first condition forces x ≢ 2 mod 3 and d = 5x−1
or, only when 3 divides x, d = 5x−2. Neither 3 nor 5 divides d.
See [CofaceFive](A211384Track22CofaceFive.lean).

[FiniteCofaceTrimDescent](A211384Track22FiniteCofaceTrimDescent.lean)
allows different deletions and different tests with B in place of T
on the two sides. It also strengthens the preceding two-deletion
criterion at z = rsx, x > 1. With G and B as in that criterion,

    Y^k G^(k+1) a(x) < B^(k+1)    whenever 3^(k+1) < rs.

There is no further hypothesis on earlier moduli.

### Separation at small divisors and a single large multiplier

At any Peak with z ≥ 1140 and x dividing qz, 0 < x < 70 gives
Q_p(x) < Q_p(z). For fixed b,c and all sufficiently large z,
0 < x ≤ b gives c Q_p(x) < Q_p(z), uniformly in p,q. See
[FiniteReturnFar](A211384Track22FiniteReturnFar.lean) and
[FiniteReturnUniform](A211384Track22FiniteReturnUniform.lean).
At a Peak with largest base z ≥ 27 composite, p ≤ q and a one-sided
test, if Q_p(z) is a prime power, any of the following gives descent.

* z < 70q
* Y < 6825(J+1)
* a(z) ≤ 8(Y+6823) and Q_p(z) ≠ 2 Q_p(qz)

See [FiniteReturnFreezeDescent](A211384Track22FiniteReturnFreezeDescent.lean).

For the passing high-slot case above take composite z and put
L = ⌊log₂(z−1)⌋, H = ⌊log₂ L⌋+1 ≥ 40, b = ⌊L/(28160 H)⌋,
A = lcm(1,...,b). Fix c > 0 with (2c)^4 ≤ Y. If there are at most
s pairwise incomparable proper divisors i of z with multiplier(pi) > b
and a(pi) ∤ a(z), then there exist an i properly dividing z and a w with

    1 < z/i < (2p+1)^(8s),    p ∤ z/i,
    Y < w^(32 s² (⌊log₂(2p+1)⌋+1)).

The same w divides δ(multiplier(pi),A), δ(S,cA) and
δ(F_p(r),K_p(qz)cA) for every prime r dividing z/i. See
[FiniteGreedyOriginSpill](A211384Track22FiniteGreedyOriginSpill.lean).

After FiniteCofacePairHigh and the core modules, run

```sh
for suffix in FiniteReturnSmallData FiniteReturnSmallSheet FiniteReturnSixfold FiniteReturnNear FiniteReturnFar FiniteReturnFreeze FiniteReturnFreezeDescent FiniteReturnRatio FiniteReturnUniform FiniteGreedyOriginAccount FiniteGreedyOriginPool FiniteGreedyOriginActive FiniteGreedyOriginDebit FiniteGreedyOriginCheap FiniteGreedyOriginCover FiniteGreedyOriginDistant FiniteGreedyOriginDeep FiniteGreedyOriginDepth FiniteGreedyOriginMass FiniteGreedyOriginCharge FiniteGreedyOriginSpill FiniteCofaceTallTrim FiniteCofaceTallPower FiniteCofaceTrimFuel FiniteCofaceTrimLimit FiniteCofaceTrimBoth FiniteCofaceTrimProject FiniteCofaceTrimInner FiniteCofaceTrimBinary FiniteCofaceTrimDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Four primes in a required earlier reset

Let p = q = 5 and z = 2x ≥ 27 at a passing one-sided Peak with
Y < 2(J+1). Write K = Q₅(2x) and T = K/F₅(2). Assume

    multiplier(5x) ≥ 2,    56T ≤ gcd(Q₅(x),Q₂(x)) a(x).

Then x ≢ 2 mod 3 and there is a d = 5x−1, or d = 5x−2 with
3 dividing x, such that

    a(d) = M(d) > max(2a(d−1),Y²),    a(5x) ≤ 4a(d).

This d is coprime to 15, has gcd(d,x) ≤ 2 and has **at least four
distinct prime factors**. The absence of such support in both
admissible positions suffices for descent. See
[FiniteCofaceBackFour](A211384Track22FiniteCofaceBackFour.lean).

In particular, projecting the Peak to Q₅(5x) ≤ K and comparing
at ⌈5x/3⌉ gives a(6x) ≤ 4 K Y. Consequently a(3x) Y² < 144 K a(x).
For d = 2qry with just three primes, 7 ≤ q < r, combine the two
odd deletions at max(qy,⌈2ry/3⌉). This forces 11 a(d) ≤ a(3x) Y,
impossible since 14 K ≤ a(d). See
[FiniteCofaceBackRamp](A211384Track22FiniteCofaceBackRamp.lean)
and [FiniteCofaceBackStack](A211384Track22FiniteCofaceBackStack.lean).

### Earlier quotient increases and common multiplier factors

At a passing one-sided Peak with z ≥ 27 let S = requirement(p,q,z).
Suppose a prime t divides S and does not divide a loss denominator
at an earlier strict rise as in OriginRise. Then p ≠ q and the full
power of t in S divides one jointBlockCell for distinct primes r,s
dividing z with r ≠ p and s ≠ q. Each deletion removes the entire
prime power from z, except that a binary deletion removes just 2.
Moreover t ∤ Q_r(x) whenever x > 1, rx divides pz and either r is
odd or pz/(rx) is odd. Likewise for s and qz.
See [FiniteJointLossConcentrate](A211384Track22FiniteJointLossConcentrate.lean).

Allowing products of earlier repeated-prime denominators in jointPush
and restricting the pairs to jointInside gives W = jointShelfUsed.
For composite z, Y < 2(J+1) implies Y < (2W)². The case
a(z) ≤ 8(Y−1) and Q_p(z) ≠ 2 Q_p(qz) gives Y < (16W)².
See [FiniteJointLossShelfDescent](A211384Track22FiniteJointLossShelfDescent.lean).

In the high-slot case with z composite and H = jointBits z ≥ 40
put B = ⌊log₂(z−1)/(112640 H)⌋, A = lcm(1,...,B) and
C(p,s) = 8s²(⌊log₂(2p+1)⌋+1). Bound by s the size of any family
of incomparable proper divisors i of z with multiplier(pi) > B
and a(pi) ∤ a(z), and use t on the q side. If (2c)^8 ≤ Y with c > 0,
there exist proper divisors i,j of z and a common factor w with

    Y < w^(4 C(p,s) C(q,t)),    z/i < (2p+1)^(8s),    z/j < (2q+1)^(8t).

It divides the multipliers at pi and qj after cancelling A. It also
divides S and every lossDiv(p,q,u) for proper divisors u of z
divisible by both i,j, after cancelling cA. For p = q it suffices
that (2c)^4 ≤ Y and (2p+1)^(8s) ≤ z to get a single such i > 1
with Q_p(i) < Q_p(pi) and Y < w^(8 C(p,s)). See
[FiniteGreedyOriginJointSpill](A211384Track22FiniteGreedyOriginJointSpill.lean)
and [FiniteGreedyOriginSquareSpill](A211384Track22FiniteGreedyOriginSquareSpill.lean).

After FiniteCofaceTrimDescent and the core modules, run

```sh
for suffix in FiniteJointLossOmit FiniteJointLossConcentrate FiniteJointLossRange FiniteJointLossConcentrate FiniteJointLossWall FiniteJointLossInside FiniteJointLossSlopeCost FiniteJointLossSlopeRows FiniteJointLossSlopePair FiniteJointLossShelf FiniteJointLossShelfDescent FiniteGreedyOriginJointSum FiniteGreedyOriginJointBook FiniteGreedyOriginJointSide FiniteGreedyOriginJointSurface FiniteGreedyOriginJointBudget FiniteGreedyOriginJointVolume FiniteGreedyOriginJointSingle FiniteGreedyOriginJointRoute FiniteGreedyOriginJointSpill FiniteGreedyOriginJointLoop FiniteGreedyOriginSquareMod FiniteGreedyOriginSquareSource FiniteGreedyOriginSquareChain FiniteGreedyOriginSquareCost FiniteGreedyOriginSquareDebt FiniteGreedyOriginSquareMass FiniteGreedyOriginSquareStrict FiniteGreedyOriginSquareSpill FiniteCofaceBackThree FiniteCofaceBackOdd FiniteCofaceBackPrice FiniteCofaceBackChoice FiniteCofaceBackTwo FiniteCofaceBackRamp FiniteCofaceBackStack FiniteCofaceBackFour
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Every small deletion requires an earlier multiplier

Let z = rx ≥ 20 at a Peak, r > 1 and either p ≠ 2 or r odd.
For 3r ≤ q, projection to Q_p(qx) ≤ Q_p(z) gives

    a(z)² ≤ a(qx) a(⌈z/2⌉),    a(z) ≤ F_q(r) a(⌈z/2⌉).

This holds also for composite r, with F_q(r) = δ(a(qx),a(z)).
At r = 2 and x > 1, Q₂(x)^(k+1) < Q_q(x) and Q₂(x)^k < F_q(2)
whenever 2^(k+1)(p+1) ≤ pq+1. For p,q ≥ 5, x ≥ 14 and r = 2,
every d with 2d ≤ qx satisfies a(d) a(z) ≤ a(qx) Y.
See [CofaceReflectAll](A211384Track22CofaceReflectAll.lean),
[CofaceReflectFactor](A211384Track22CofaceReflectFactor.lean) and
[CofaceReflectProper](A211384Track22CofaceReflectProper.lean).

At a passing one-sided Peak with z ≥ 27 and Y < 2(J+1),
every such r with 3r ≤ q or with r = 2 and q ≥ 5 satisfies
F_q(r) > Y. Thus for any b > 0 and n with x < 2^n and b^n ≤ Y,
some positive i dividing x must satisfy

    gcd(multiplier(qi), δ(a(qi),a(z))) ∤ b.

A single eligible r for which all these gcds divide b suffices for
descent at composite z. See
[FiniteCofaceReflectDebt](A211384Track22FiniteCofaceReflectDebt.lean).

Under the hypotheses of the preceding five-side reset result the
same d now has **at least six distinct prime factors** and
Y⁵ < 5184 a(d). For odd d, bound all prime deletion terms by Y and
remove the common lower endpoints. For d = 2u we have Y² < 144 K₂(u).
Pairing up to four odd deletions in decreasing order gives the reverse
inequality, using the shared factor at least a(⌊√d⌋) from the first
pair when there are at least three deletions.
See [FiniteCofaceBackSix](A211384Track22FiniteCofaceBackSix.lean).

### Common factors with a bound only on the number of primes

For a passing one-sided Peak with composite z ≥ 27 and Y < 2(J+1),
let s ≥ ω(z), c > 0 with (2c)^4 ≤ Y, and

    B(p,s) = (1+⌊log₂((2p+1)^(8s))⌋)^s.

There are positive proper divisors i,j of z and a common factor w with

    z/i < (2p+1)^(8s²),    z/j < (2q+1)^(8s²),
    Y < w^(4 B(p,s) B(q,s)).

It divides both multipliers at pi and qj, δ(S,c) and δ(lossDiv(p,q,u),c)
at every proper divisor u of z divisible by i and j. For each prime r
dividing z/i it also divides δ(F_p(r),K_p(qz)c), and likewise for q,j.
At equal sides, if (2p+1)^(8s²) ≤ z there is a single i > 1 in this
range with Q_p(i) < Q_p(pi) and Y < w^(8 B(p,s)), with w dividing
multiplier(pi), δ(S,c) and δ(lossDiv(p,p,i),c).
See [FiniteGreedyOriginMesh](A211384Track22FiniteGreedyOriginMesh.lean)
and [FiniteGreedyOriginSquareNear](A211384Track22FiniteGreedyOriginSquareNear.lean).

### A two-prime denominator

Suppose p is no larger than any prime dividing z at a passing
one-sided Peak with z ≥ 27 composite. Assume either

* Y < 6(J+1) and ω(S) ≤ 2, or
* a(z) ≤ 8(Y+4), Q_p(z) ≠ 2 Q_p(qz) and ω(lossDiv(p,q,z)) ≤ 2.

Then p = 2 forces 15 dividing z, and p = 3 forces 5 and at least one
of 7,11,13 dividing z. For p ≥ 5 there are primes r,s dividing z
with p < r < s, r ≤ p², s < pr and no ReturnEdge for p,r,s.
See [FiniteReturnPairDescent](A211384Track22FiniteReturnPairDescent.lean).

After FiniteCofaceBackFour and the core modules, run

```sh
for suffix in FiniteGreedyOriginTower FiniteGreedyOriginTowerHeight FiniteGreedyOriginTowerStep FiniteGreedyOriginTowerWalk FiniteGreedyOriginTowerSplit FiniteGreedyOriginTowerSparse FiniteGreedyOriginTowerRise FiniteGreedyOriginTowerDemand FiniteGreedyOriginTowerSquare FiniteGreedyOriginDigit FiniteGreedyOriginBox FiniteGreedyOriginPocket FiniteGreedyOriginWallet FiniteGreedyOriginGrid FiniteGreedyOriginMesh FiniteGreedyOriginSquareGrid FiniteGreedyOriginSquareNear FiniteReturnRatioCap FiniteReturnGapCap FiniteReturnGapDescent FiniteReturnGapWindow FiniteReturnPacket FiniteReturnPacketEdge FiniteReturnPair FiniteReturnPairDescent FiniteCofaceBackOddSix FiniteCofaceBackFees FiniteCofaceBackEvenSix FiniteCofaceBackSix FiniteCofaceReflectDebt
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Separating the multiplier at qx from its proper divisors

Suppose z = rx, r and q distinct primes, x > 1, at a Peak with
a(qz) = M(qz). For each prime power t^k with k > 0 dividing
both multiplier(qx) and Q_r(x), there is a prime s ≠ r with
qx = sv and v > 1 such that

    t^k divides lossDiv(s,r,v),    Q_s(v) < Q_s(rv).

Indeed if t is missing from Q_r(qx), take s = q. Otherwise the
reset at qz forces some other deletion s to have t absent from
Q_s(rv). See [CofaceReflectDirect](A211384Track22CofaceReflectDirect.lean)
and [FiniteCofaceReflectPayment](A211384Track22FiniteCofaceReflectPayment.lean).

Take any positive b divisible by all lossDiv(s,r,v) with s ≠ r
prime, qx = sv and v > 1. Then multiplier(qx) divides F_q(r) b.
For each positive proper divisor i of x put

    P(u,i) = gcd(multiplier(ui), δ(a(ui),a(x))).

Take c > 0 divisible by every gcd(P(q,i), P(r,j)). When a(z) = M(z)
and x ≤ 2^n, we have

    Q_q(x) divides F_q(r) c^n b.

Consequently, for r < q, z ≥ 27 composite, the one-sided condition
and Y < 2(J+1), the inequality F_q(r) c^n b ≤ Y suffices for descent.
For q < 2r both families defining c are strictly below z.
See [FiniteCofaceReflectEarlier](A211384Track22FiniteCofaceReflectEarlier.lean)
and [FiniteCofaceReflectDescent](A211384Track22FiniteCofaceReflectDescent.lean).

### Lower bounds for several exceptional factors

At any Peak with z = rx and r > 1 assume p ≠ 2 or r odd.
If 2r < q and x ≥ 4 then X² ≤ a(qx) Y and X ≤ F_q(r) Y.
If z ≥ 20, 4ur ≤ 3q and 2^(k+1) ≤ u+1, then

    Q₂(⌈z/2⌉)^k ≤ F_q(r).

See [CofaceReflectTwo](A211384Track22CofaceReflectTwo.lean) and
[CofaceReflectRepeat](A211384Track22CofaceReflectRepeat.lean).
For a passing one-sided Peak with z ≥ 27 and Y < 2(J+1), take a
set L of such r with 4ur ≤ 3q and pairwise lcm greater than q.
Suppose k > 0, 2^(k+|L|) ≤ u+1, z ≤ 2^n, b > 0 and b^n ≤ Y^k.
For each r in L some positive i divides z/r but no other z/s
with s in L, and gcd(multiplier(qi),δ(a(qi),X)) fails to divide b.
See [FiniteCofaceReflectPrivate](A211384Track22FiniteCofaceReflectPrivate.lean)
and [FiniteCofaceReflectWidth](A211384Track22FiniteCofaceReflectWidth.lean).

### Disjoint sets of deletions and a restriction at two and three

At a passing one-sided Peak with z ≥ 27 write S = requirement(p,q,z).
For any d > 0 divisible by riseZ(p,q,z), some subset e of the
prime factors of z satisfies

    S ≤ gcd(S,d) jointCutBill(p,q,z,d,e)^4.

The two sides use primes in e and outside e respectively. The
common factor is further restricted by six earlier numerators and
five earlier denominators for each pair. With Y < 2(J+1), if t^n
exactly divides S, n > 0, then t^⌈n/3⌉ divides a denominator at
an earlier strict rise or divides all six numerators for every
pair specified by JointSixAll at the top of the two chains.
See [FiniteJointLossCutBill](A211384Track22FiniteJointLossCutBill.lean)
and [FiniteJointLossAllSix](A211384Track22FiniteJointLossAllSix.lean).

When p = 2, q = 3 and z is odd composite, let b divide S with
at most two distinct prime factors and Y < 6b. Then 105 divides z.
Writing C(r,s) = jointCell(2,3,z,r,s), we have b dividing
lcm(C(3,5), C(5,7)) or lcm(C(3,7), C(5,5)), with both cells
in the selected pair greater than one. See
[FiniteReturnCommonResult](A211384Track22FiniteReturnCommonResult.lean).

After FiniteCofaceReflectDebt and the core modules, run

```sh
for suffix in FiniteJointLossNumerators FiniteJointLossSix FiniteJointLossMixedGains FiniteJointLossTransferSix FiniteJointLossAllSix FiniteJointLossArrows FiniteJointLossCutToggle FiniteJointLossCutAverage FiniteJointLossCutEdge FiniteJointLossCut FiniteJointLossCutSides FiniteJointLossCutItem FiniteJointLossCutBill FiniteJointLossCutDescent FiniteReturnCommon FiniteReturnCommonSide FiniteReturnCommonPair FiniteReturnCommonLeft FiniteReturnCommonCross FiniteReturnCommonTernary FiniteReturnCommonResult FiniteCofaceReflectCut FiniteCofaceReflectOutside FiniteCofaceReflectPrivate FiniteCofaceReflectWidth FiniteCofaceReflectPool FiniteCofaceReflectValue FiniteCofaceReflectExtract FiniteCofaceReflectPair FiniteCofaceReflectPayment FiniteCofaceReflectCost FiniteCofaceReflectLower FiniteCofaceReflectLowerCommon FiniteCofaceReflectEarlier FiniteCofaceReflectDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A second large modulus above the base

At a peak with 5 ≤ p ≤ q, put t = ceil(pz/(p−2)), m = multiplier(pqz).
Projection below the peak gives slots · X < m a(t).
A largest modulus in (z,t] controls the total increase by greedy rounding.
At a passing one-sided peak with high slots, z ≥ 3001 and 2m² ≤ Y,
Peak.forward_five forces some z < d ≤ t with at least five distinct odd
prime factors and Y³ < 8d M(d).

For 11 ≤ p ≤ q and 16m²(t−z) ≤ a(⌊√z⌋), Peak.forward_eight gives
at least eight distinct prime factors and Y⁴ < 16m²(t−z) M(d).
In both results a fixed polynomial bound on m suffices eventually.
The two polynomial theorems give descent for composite z when the specified
index is absent. The new estimate Prior.forward_modulus bounds
M(d) a(⌊√d⌋) by a(w)⁴ for 3d ≤ 4w and four through seven distinct primes.
For d = l x with l the least prime, compare the quotients at x/r for
the other primes r. Interpolation at two consecutive scales handles
the odd pairs with 4l > 3r. Repeated doubling covers the cost for l ≥ 23.
The even case handles r = 3 separately.

For composite z ≥ 27 under the same fit and slot conditions,
Peak.return_near_pair applies when p ≥ 5, all prime factors of z are
at least p and some s dividing Q_p(z) has at most two distinct primes
with Q_p(z) ≤ 6s. It forces primes p < r < t dividing z with t < 2p,
or (r,t) = (2p−3,2p+1), or r = 2p−1 and 2p+3 ≤ t < 3p.
For p = 2 and odd z, if instead Y < 6s with the same divisibility and
support bound, Peak.joint_peel_nine forces at least nine distinct prime
factors of z. Peak.joint_strip_row gives z = 15x,
a(5x) a(3x) < 6a(6x), and at least seven distinct prime factors of
C(3,5,x)/gcd(C(3,5,x),d) for every 1 ≤ d ≤ a(⌊x/9⌋).
The candidate satisfying all applicable conditions remains open.

After FiniteCofaceReflectDescent and the core modules, run

```sh
for suffix in FiniteReturnPayPair FiniteReturnInterp FiniteReturnDouble FiniteReturnTwoScale FiniteReturnTwoRise FiniteReturnPairRange FiniteReturnShape FiniteReturnShapeIndices FiniteReturnShapeRange FiniteReturnShapeLast FiniteReturnShapeResult FiniteJointLossDiagonal FiniteJointLossRatio FiniteJointLossRatios FiniteJointLossShiftBound FiniteJointLossPeel FiniteJointLossPeelSix FiniteJointLossPeelPay FiniteJointLossPeelCover FiniteJointLossPeelSquare FiniteJointLossPeelNine FiniteJointLossStripPay FiniteJointLossStripC FiniteJointLossStripSeven FiniteJointLossStripRow FiniteJointLossStripNeeds FiniteCofaceForwardLarge FiniteCofaceForwardFive FiniteCofaceForwardDescent FiniteCofaceForwardFourth FiniteCofaceForwardOdd FiniteCofaceForwardWeight FiniteCofaceForwardWeights FiniteCofaceForwardCollect FiniteCofaceForwardReserve FiniteCofaceForwardOddFee FiniteCofaceForwardEven FiniteCofaceForwardFront FiniteCofaceForwardEvenFee FiniteCofaceForwardModulus FiniteCofaceForwardEight FiniteCofaceForwardEightDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Iterating a quotient decrease across consecutive intervals

Under Prior n let 1 < w, p prime, py ≤ n and Q_p(y) k < b Q_p(w).
If 0 < c, 2(c+1) ≤ p and 4(c+1)² w ≤ y, then

    k a(cw) < b a((c+1)w).

Round pc/(c+1) up to u and y/((c+1)w) up to an odd v.
The product uv(c+1)w lies strictly below py. Apply the earlier
product inequality there, cancel a(y), and use Q_p(w) ≤ Q_p(cw).
See [CofaceWalkStep](A211384Track22CofaceWalkStep.lean).

At a passing one-sided peak with z ≥ 27 and Y < 2(J+1), in one
common orientation, for every divisor r > 1 of z and every k ≥ 1,

    2(k+1) ≤ p,    4(k+1)² r ≤ q    imply    Y^k < 6^k F_q(r).

Indeed take w = z−1, y = qz/r and c from 2 through k.
Projection to the deletion supplies the final factor Y/6.
For a nonempty family L of these r with pairwise lcm greater than q,
assume z ≤ 2^n and

    6^k lcm(1,...,b)^n Y^(|L|−1) ≤ Y^k.

Then each r requires a divisor i of z/r dividing no other z/s
in the family with multiplier(qi) > b and a(qi) not dividing X.
The resulting indices are incomparable under divisibility.
See [FiniteCofaceWalkWidth](A211384Track22FiniteCofaceWalkWidth.lean)
for the descent criterion at composite z.

### Two losses sharing an earlier gain

At such a peak with composite z and ω(z) ≤ s set
H = c lcm(1,...,b)^(1+⌊log₂(pqz)⌋), B = (1+⌊log₂((2p+1)^(8s))⌋)^s.
If c > 0 and (4 H^B)^4 ≤ Y, some proper divisor i of z has

    z/i < (2p+1)^(8s²),    p ∤ z/i,    H C_i < x

for a divisor x of multiplier(pi) and of every F_p(r) at primes
r dividing z/i. Here C_i is the credit in the earlier product test.
Either multiplier(pi) > c multiplier(pqi) or the latter multiplier
shares a prime power above b with a multiplier at an incomparable
divisor of pqz. See [FiniteGreedyOriginForeignPair](A211384Track22FiniteGreedyOriginForeignPair.lean).

For equal sides and s ≥ 2 assume z ≥ (2p+1)^(8s²), d > 0 and
originForkLimit(p,z,b,d,s)^4 ≤ Y. Unless a prime power above b
is shared by two multipliers at incomparable proper divisors of p²z,
there are two such losses at incomparable i and u with c = d.
They share a divisor j with d multiplier(pj) < multiplier(p²j).
See [FiniteGreedyOriginForkResult](A211384Track22FiniteGreedyOriginForkResult.lean).
Neither alternative has yet been excluded in general.

After FiniteCofaceForwardEightDescent and the core modules, run

```sh
for suffix in FiniteGreedyOriginPrefix FiniteGreedyOriginLedger FiniteGreedyOriginForeign FiniteGreedyOriginForeignBound FiniteGreedyOriginForeignTop FiniteGreedyOriginForeignCredit FiniteGreedyOriginForeignPair FiniteGreedyOriginProperCredit FiniteGreedyOriginRetain FiniteGreedyOriginRetainPrice FiniteGreedyOriginRetainDeep FiniteGreedyOriginRetainSlab FiniteGreedyOriginRetainUnion FiniteGreedyOriginRetainCaps FiniteGreedyOriginRetainOuter FiniteGreedyOriginRetainSheet FiniteGreedyOriginRetainCenter FiniteGreedyOriginRetainThreat FiniteGreedyOriginRetainReflect FiniteGreedyOriginRetainCross FiniteGreedyOriginRetainFlip FiniteGreedyOriginRetainConclusion FiniteGreedyOriginFork FiniteGreedyOriginForkBudget FiniteGreedyOriginForkRoot FiniteGreedyOriginForkCompare FiniteGreedyOriginForkThreat FiniteGreedyOriginForkTips FiniteGreedyOriginForkResult FiniteCofaceWalkCut FiniteCofaceWalkPrivate FiniteCofaceWalkWidth
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A logarithmic restriction on the smaller prime

Suppose a passing one-sided Peak with z ≥ 27 and Y < 2(J+1).
Set w = z−1, L = ⌊log₂ w⌋ and B = 16(4L+16)². Then

    min(p,q) < B.

In fact, orient the sides so that Y Q_p(z) < 6 Q_p(w).
Then p < 4(4L+16) or q < B. The proof uses two estimates.

* Up to 3w every prime deletion except possibly the half-index
  is at most w. Bound the half-index by the greedy recurrence up
  through 2w and sum the increments again. This gives a(3w) ≤ Y^(2L+8).
  See [FiniteCofaceSlowTriple](A211384Track22FiniteCofaceSlowTriple.lean).
* For p,q ≥ 60, cover pw and qz by multiples of 3w with product
  divided by 3w at most 2pqz/5. Round the latter index up to an
  odd multiple of any d > 1 with 20d ≤ pqz. The earlier product
  and quotient comparisons give Y² Q₂(d) < 6 a(3w).
  See [CofaceSlowCap](A211384Track22CofaceSlowCap.lean).

If both bounds on the sides fail, take i = 4L+16, d = iw.
Iterating the preceding quotient decrease from iw to 2iw gives
Y^i ≤ 6^i Q₂(d), a contradiction by
[FiniteCofaceSlowLimit](A211384Track22FiniteCofaceSlowLimit.lean).
For fixed p = 2i+1 the interval argument also gives
Y^(is+1) < 6^(is+1) F_q(r) whenever 2(p−1)(i+1)2^s r ≤ q,
r > 1 and r divides z. See [CofaceSlowFactor](A211384Track22CofaceSlowFactor.lean).

Now assume 3 ≤ p ≤ q. Under the size conditions in FiniteFourthJoint
a prime r ≠ p dividing z with F_p(r) > r^b and F_p(r)^50688 > z can
be taken at most B^(⌊√⌊log₂ z⌋⌋+2). In particular r^k < z whenever
max(16,8k) ≤ ⌊log₂⌊log₂ z⌋⌋. Failure to find such a prime gives
descent for composite z by
[FiniteCofaceSlowDescent](A211384Track22FiniteCofaceSlowDescent.lean).
The exceptional factors at these smaller primes remain open.

### Shared gains and binary restrictions

For equal sides, composite z and no shared prime power above b
between incomparable multipliers on divisors of p²z, divide each
multiplier by its gcd with lcm(1,...,b). If originCutPrice ≤ Y,
a family of at least two prime deletions has the following property.
For each deletion the product at the lower indices on its private
rows dominates that at the upper indices. On its shared rows
the reverse strict inequality holds. The precise factors and
descent test appear in
[FiniteGreedyOriginContestResult](A211384Track22FiniteGreedyOriginContestResult.lean).

In the odd binary case of Peak.joint_strip_row, seven distinct primes
above five dividing 5x lie within a ratio of 58. See
[FiniteJointLossStripPanel](A211384Track22FiniteJointLossStripPanel.lean).
Separately at any passing one-sided binary Peak with z ≥ 26,
Q₂(z−1) ≤ Q₂(z), q ≥ z^5 and X ≤ 4Y, z is even and
Q_z(q−1) = Q_(z−1)(q)+1. For every i dividing z−1,
gcd(Q₂(q),Q_z(q−1)) divides Q₂(qi)−Q₂(q) and 2Y Q₂(qi) < X Q₂(z).
See [FiniteReturnTieRow](A211384Track22FiniteReturnTieRow.lean).

After FiniteCofaceWalkWidth and the core modules, run

```sh
for suffix in FiniteGreedyOriginClean FiniteGreedyOriginPure FiniteGreedyOriginCapture FiniteGreedyOriginColumn FiniteGreedyOriginSandwich FiniteGreedyOriginParallel FiniteGreedyOriginParallelRow FiniteGreedyOriginParallelTotal FiniteGreedyOriginContest FiniteGreedyOriginContestCut FiniteGreedyOriginContestFamily FiniteGreedyOriginContestResult FiniteJointLossStripTail FiniteJointLossStripTriple FiniteJointLossStripPanel FiniteJointLossStripWide FiniteJointLossStripSub FiniteJointLossStripSelected FiniteJointLossStripActive FiniteJointLossStripDebit FiniteJointLossStripUniq FiniteJointLossStripFamily FiniteJointLossStripMultiplier FiniteReturnFirstTie FiniteReturnTieRow FiniteReturnTieLength FiniteCofaceSlowModulus FiniteCofaceSlowTriple FiniteCofaceSlowLimit FiniteCofaceSlowBound FiniteCofaceSlowRoot FiniteCofaceSlowExponent FiniteCofaceSlowRadius FiniteCofaceSlowDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A polynomial bound for every slot count

At any Peak with p,q ≥ 60, z ≥ 24, put U = Q_p(z), R = Q_p(qz).
Without any rounding assumptions, for 1 < d ≤ pqz/20 we have

    U Q₂(d) < R Q₃(z).

In particular for positive i with 4i ≤ p and 16i² ≤ q we obtain
U^(i+1) < R^(i+1) Q₃(z) by iterating from iz to 2iz.
See [FiniteCofaceSlowRatio](A211384Track22FiniteCofaceSlowRatio.lean).

Now assume z ≥ 27 and the one-sided test passes at Y+2.
Write w = z−1, B = ⌊log₂ a(3w)⌋+1, J = slots and m = multiplier(pqz).
For 16i² ≤ min(p,q) and any 2 ≤ k ≤ J, we have

    (kY)^(i+1) J^i Y < (Y+1+3k)^(i+1) m^i a(3w).

See [FiniteCofaceSlowAll](A211384Track22FiniteCofaceSlowAll.lean).
Even when J = 1, the previous row yields 3R < 2Q_p(w).
For 4i ≤ p and 16i² ≤ q, i positive, the growth argument at w
therefore gives 3^i Y < 2^i a(3w). Dropping the lower bounds of
60 on the primes we conclude in all cases

    p < 8B or q < 64B²,    B³ ≤ (3z)⁴.

Failure gives an earlier composite unit step at composite z.
See [FiniteCofaceSlowPlainCube](A211384Track22FiniteCofaceSlowPlainCube.lean).

### Prime powers on distinct earlier rows

For a passing one-sided Peak with composite z ≥ 27 let A = lcm(1,...,b).
Assume A^(1+⌊log₂z⌋) ≤ d, Ac ≤ d and d^ω(z) z^k ≤ AJ.
Then some r with i = z/r satisfies both

    c r^k cofaceAsk(q,p,z,i) < F_p(r),
    c r^k G(p,r,i) < G(p,r,qi),

or a family of at least two deletions has pairwise coprime private
factors above d r^k. Each factor shares a prime power above b with
a multiplier at pu for some u dividing just that deletion within the
family. Every bipartition forces a prime power above b shared by a pair
of cofaceAsk values across the two parts.
See [FiniteGreedyOriginBlocResult](A211384Track22FiniteGreedyOriginBlocResult.lean).

At a binary Peak with composite z ≥ 29, if s divides the lcm of
at most two F₂(r) at odd prime deletions and Y < s a(⌊z/29⌋),
then z = 15x and s divides δ(lcm(a(10x),a(6x)),X).
In the passing high-slot case with odd z, at most two primes
in S = requirement(2,q,z) force at least ten distinct primes in z,
including eight above five in a ratio below 213.
For any fixed polynomial bound on positive d and all sufficiently
large z this still holds with S/gcd(S,d) in place of S, with no
bound on q. See [FiniteJointLossTwinDescent](A211384Track22FiniteJointLossTwinDescent.lean)
and [FiniteJointLossPlacePoly](A211384Track22FiniteJointLossPlacePoly.lean).

After FiniteCofaceSlowDescent and the core modules, run

```sh
for suffix in FiniteGreedyOriginBloc FiniteGreedyOriginBlocPrivate FiniteGreedyOriginBlocPrice FiniteGreedyOriginBlocTag FiniteGreedyOriginBlocSource FiniteGreedyOriginBlocRoute FiniteGreedyOriginBlocLink FiniteGreedyOriginBlocReverse FiniteGreedyOriginBlocResult FiniteJointLossStripLarge FiniteJointLossStripPrivate FiniteJointLossStripLine FiniteJointLossStripConsequence FiniteJointLossStripGrowth FiniteJointLossStripRate FiniteJointLossTwin FiniteJointLossTwinPair FiniteJointLossTwinShift FiniteJointLossTwinPeel FiniteJointLossTwinBound FiniteJointLossTwinTail FiniteJointLossTwinSelect FiniteJointLossTwinActive FiniteJointLossTwinFamily FiniteJointLossTwinResult FiniteJointLossTwinRate FiniteJointLossTwinDescent FiniteJointLossPlace FiniteJointLossPlacePair FiniteJointLossPlaceFull FiniteJointLossPlacePrice FiniteJointLossPlaceFamily FiniteJointLossPlaceLines FiniteJointLossPlaceDescent FiniteJointLossPlacePoly FiniteCofaceSlowRatio FiniteCofaceSlowBoth FiniteCofaceSlowSlots FiniteCofaceSlowAll FiniteCofaceSlowWeakCount FiniteCofaceSlowBits FiniteCofaceSlowPlain FiniteCofaceSlowPlainCube
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### An upper bound including the cancelled part of a deletion

At a Peak with p,q ≥ 60, z ≥ 24 and p ≤ 2^i, for any 1 < d ≤ z,

    Q_p(d) Q_p(z)^i ≤ (Q₃(z) Q_p(qz))^i.

At each step halve p rounding up and bound the remaining quotient
by doubling. All the required doubling indices are at most pz.
Take z = rx with r,x > 1, J = slots and m = multiplier(pqz).
The exact cancellation formula now gives

    F_p(r) gcd(Q_p(x),Q_r(x)) J^i < (Q₃(z) m)^i.

This holds before any hypothesis on rounding. In particular the
same bound holds at the exceptional prime of FiniteCofaceSlowDescent
when k is positive. For p ≤ q and the conditions of that result,
if every r ≠ p dividing z with r^k < z satisfies

    (Q₃(z) m)^i ≤ r^b gcd(Q_p(x),Q_r(x)) J^i,

we get an earlier composite unit step.
See [FiniteCofaceSlowGCD](A211384Track22FiniteCofaceSlowGCD.lean).

### Removing small prime powers before selecting the rows

At a passing one-sided Peak with composite z ≥ 27 and Y < 2(J+1)
put L = ⌊log₂(z−1)⌋, H = ⌊log₂ L⌋+1, b = ⌊L/(1000000 H)⌋,
d = 2^⌊L/100000⌋. If H ≥ 72 and (2z^k)² ≤ Y, there is a nonempty
family of prime deletions i = z/r for which each private lower
factor exceeds d r^k times the corresponding private upper factor.
The factors use originDelta applied to originLowD and originHighD.
Every prime t on the private lower factor gives a power t^n > b
dividing both multiplier(pu) and δ(a(pu),X) for some u dividing i
and no other selected deletion. No bound on ω(z) is required.
See [FiniteGreedyOriginDampedResult](A211384Track22FiniteGreedyOriginDampedResult.lean).

At a passing one-sided binary Peak with z ≥ 26 the bound
Q₂(d) Q_z(q) ≤ a(q) for every 1 < d ≤ z now holds when q ≥ z^6
or when q ≥ z^4 and X ≤ 4Y. With Q₂(z−1) ≤ Q₂(z) this implies
even z and a positive tieGap at most Q₂(q)/Q₂(z), with
2 tieGap Y < X. See [FiniteReturnLogJump](A211384Track22FiniteReturnLogJump.lean).

After FiniteCofaceSlowPlainCube and the core modules, run

```sh
for suffix in FiniteReturnTieOverlap FiniteReturnTieDivisor FiniteReturnTiePrice FiniteReturnTieSteps FiniteReturnLogOdd FiniteReturnLogPrice FiniteReturnLogCharge FiniteReturnLogJump FiniteGreedyOriginDamped FiniteGreedyOriginDampedStep FiniteGreedyOriginDampedWitness FiniteGreedyOriginDampedUpper FiniteGreedyOriginDampedLift FiniteGreedyOriginDampedMove FiniteGreedyOriginDampedDelta FiniteGreedyOriginDampedPaths FiniteGreedyOriginDampedNetwork FiniteGreedyOriginDampedResult FiniteCofaceSlowRetained FiniteCofaceSlowRequired FiniteCofaceSlowGCD
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Short ranges for both prime deletions and recovery of the full exponent

Write S = requirement, L = ⌊log₂ z⌋ and D(u,v) = u/gcd(u,v).
At any Peak with composite z ≥ 27, for any positive integer m let

    H_p(m) = p^(⌊√(m ⌊log_p z⌋)⌋ + 2),
    P_p(m) = ∏ F_p(r) over prime r | z with r ≠ p and r > H_p(m).

Then P_p(m)^m ≤ Y, including p = 2. Put P = P_p(4), R = P_q(4),
B = d b^(2L+1), E = D(S,P R B), with b,d positive.
If Y < 2(J+1) then Y < (2 B E)². This part needs no rounding test.
See [FiniteCofaceTailBound](A211384Track22FiniteCofaceTailBound.lean).

At a passing one-sided Peak, choose irredundant covers of E from
the two sets of primes up to H_p(4) and H_q(4) as in tailRow.
For each prime t dividing E, some pair of selected r,s gives
i | z/r and j | z/s with the following properties, writing v for
the exponent at t.

* Both earlier multipliers at pi and qj contain t^(v(b)+1).
  This power also divides the top multiplier or lossDiv.
* The exponent of cornerRaw at i,j is at least v(E)+v(d)+3v(b).
* Each selected r has a distinct choice of t from the other rows
  such that i divides no other selected z/r′. The statement holds
  in the opposite direction for the selected s as well.

The estimate comes from charging each side for the distant factors
on the opposite side before matching the two powers.
See [FiniteCofaceTailFamily](A211384Track22FiniteCofaceTailFamily.lean).
The formula for originJoint is exact by
[FiniteJointLossTagNew](A211384Track22FiniteJointLossTagNew.lean).

### Additional necessary conditions

For p = 2 and odd z ≥ 15000 with jointTagBits z ≥ 12, let w =
jointTagGoal z. In the passing high-slot case under JointPlaceSparse,
including 15 ∤ z or at most nine distinct prime factors, at least
three distinct rows carry distinct prime bases with powers above w
even after allowing any 0 < d ≤ z^w. See
[FiniteJointLossTagDescent](A211384Track22FiniteJointLossTagDescent.lean).
The binary threshold q ≥ z^6 in the previous section improves to
q ≥ z^5. In fact Q₃(i)² Q_z(q) ≤ a(q) for every 1 < i ≤ z.
See [FiniteReturnLogFifth](A211384Track22FiniteReturnLogFifth.lean).

For arbitrary p and q ≤ z, retain the setup of the preceding
section with H ≥ 72 and (2z^k)² ≤ Y. Either a shifted base qz/r
has the two incomparable earlier multipliers in OriginShift, or
the family can be taken to have at least two members, with full
Q_p(qi) as the upper terms. Across every proper nonempty split,
the gcd of the two upper LCMs exceeds d times the gcd of the lower
LCMs. See [FiniteGreedyOriginRaisedResult](A211384Track22FiniteGreedyOriginRaisedResult.lean).

After FiniteCofaceSlowGCD and the core modules, run

```sh
for suffix in FiniteJointLossTag FiniteJointLossTagWitness FiniteJointLossTagHit FiniteJointLossTagCell FiniteJointLossTagNew FiniteJointLossTagFamily FiniteJointLossTagThree FiniteJointLossTagPoly FiniteJointLossTagRate FiniteJointLossTagDescent FiniteReturnLogTri FiniteReturnLogFifth FiniteGreedyOriginRaised FiniteGreedyOriginRaisedWide FiniteGreedyOriginRaisedSupply FiniteGreedyOriginRaisedPair FiniteGreedyOriginRaisedColumn FiniteGreedyOriginRaisedRates FiniteGreedyOriginRaisedPrice FiniteGreedyOriginRaisedResult FiniteCofaceTailCount FiniteCofaceTailWeight FiniteCofaceTailSplit FiniteCofaceTailDebt FiniteCofaceTailBound FiniteCofaceTailCost FiniteCofaceTailHit FiniteCofaceTailGrid FiniteCofaceTailSelect FiniteCofaceTailPrivate FiniteCofaceTailFamily
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Complete primary components in a short interval of deletion primes

Consider a passing one-sided Peak with composite z ≥ 27, p ≤ q,
Y < 2(J+1). Set L = ⌊log₂(z−1)⌋, H = 1+⌊log₂ L⌋,
w = ⌊L/(1000000 H)⌋, b = lcm(1,...,w). For H ≥ 16, 1 ≤ d ≤ z^w
and positive k with

    (2⌊log₂⌊log₂ z⌋⌋+12) 16 k² ≤ ⌊log₂ z⌋,

there is a prime r ≠ p dividing z with r^k < z and a divisor v
of F_p(r) greater than 2^⌊L/25000⌋ r^w. This works also for p = 2.
Every prime t dividing v admits s ≤ H_q(4) in the preceding notation,
a prime dividing z different from q, and i | z/r, j | z/s satisfying

* The full t-part of v divides D(cornerRaw(i,j),d).
* Some power of t above w divides both greedy multipliers at pi,qj
  and at least one of multiplier(pqz) and lossDiv(p,q,z).

See [FiniteCofaceTailDescent](A211384Track22FiniteCofaceTailDescent.lean).
In fact choose two minimal sets of rows subject to the product
of full primary components of E supported on both sides exceeding
z^w times the product of all selected weights 2^⌊L/25000⌋ r^w.
Removing any nonempty subset of the two sets loses a product
strictly greater than the removed weights, counting each lost
prime just once. Within either side the individual lost products
are pairwise coprime. See [FiniteCofaceTailCut](A211384Track22FiniteCofaceTailCut.lean)
and [FiniteCofaceTailRateDescent](A211384Track22FiniteCofaceTailRateDescent.lean).

### Descent with six distinct prime factors in the odd binary case

For p = 2, z ≥ 27 composite and odd with 3 | z and at most six
distinct prime divisors, oneSided at Y+2 and Y < 2(J+1) give
an earlier composite unit step for every q. At six distinct primes
the resets at z and 2z would give 8a(2z) ≤ Y³, contradicting
the strict lower bound. See
[FiniteJointLossTernDescent](A211384Track22FiniteJointLossTernDescent.lean).

For q ≤ z, H ≥ 72 and (2z^k)² ≤ Y, the two-row result now also
has a version with no condition on shifted common factors. Use the
lower terms from F_p(z/i) and a(qi), stripping small powers, with
a(pqi) above. Each selected deletion i = z/r has an earlier
multiplier at a divisor of pi or qi carrying a prime power above w.
Steps chosen for different rows are incomparable and a prime labels
at most two rows. See [FiniteGreedyOriginPanelResult](A211384Track22FiniteGreedyOriginPanelResult.lean)
and the separate bound on shifted common factors in
[FiniteGreedyOriginSurgeResult](A211384Track22FiniteGreedyOriginSurgeResult.lean).
The remaining families have yet to be excluded.

After FiniteCofaceTailFamily and the core modules, run

```sh
for suffix in FiniteGreedyOriginSurge FiniteGreedyOriginSurgeWide FiniteGreedyOriginSurgePrice FiniteGreedyOriginSurgeFamily FiniteGreedyOriginSurgeSupply FiniteGreedyOriginSurgeRise FiniteGreedyOriginSurgePair FiniteGreedyOriginSurgeRoute FiniteGreedyOriginSurgeResult FiniteGreedyOriginPanel FiniteGreedyOriginPanelRow FiniteGreedyOriginPanelCost FiniteGreedyOriginPanelDamped FiniteGreedyOriginPanelWitness FiniteGreedyOriginPanelExact FiniteGreedyOriginPanelRate FiniteGreedyOriginPanelPrivate FiniteGreedyOriginPanelCharge FiniteGreedyOriginPanelLabels FiniteGreedyOriginPanelResult FiniteJointLossTern FiniteJointLossTernCost FiniteJointLossTernStack FiniteJointLossTernTriple FiniteJointLossTernHigh FiniteJointLossTernDual FiniteJointLossTernLegs FiniteJointLossTernSmall FiniteJointLossTernEleven FiniteJointLossTernNineteen FiniteJointLossTernAll FiniteJointLossTernDescent FiniteCofaceTailChoose FiniteCofaceTailCut FiniteCofaceTailFull FiniteCofaceTailShare FiniteCofaceTailBlock FiniteCofaceTailDouble FiniteCofaceTailRate FiniteCofaceTailTotal FiniteCofaceTailRateDescent FiniteCofaceTailShort FiniteCofaceTailForce FiniteCofaceTailException FiniteCofaceTailDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Gains at the intersection of two earlier deletions

Keep the passing one-sided Peak assumptions with composite z ≥ 27,
Y < 2(J+1), p = q and H ≥ 16. Use L, H, w, b and d as above.
Write A(i)/B(i) for Q_p(pi)/Q_p(i) in lowest terms and
W(r) = 2^⌊L/25000⌋ r^w. There is a nonempty set T of primes
r dividing z, different from p and at most H_p(4), with the
following properties at each i = z/r.

* Q_p(i) < Q_p(pi). A divisor v of F_p(r) greater than W(r)
  divides D(B(i),d b³). The v are pairwise coprime across T.
* A(i) has a divisor g > W(r) coprime to v. More precisely, g
  combines the cancelled part of A(i) with factors shared with
  the remaining rows, and W(r) A(i) < v g.

For any nonnegative h, either some two incomparable proper divisors
of p²z have greedy multipliers sharing a prime power greater than h,
or every such g divides

    lcm(1,...,h)^(4(1+⌊log₂(p²z)⌋)) lcm_{s∈T, s≠r} A(z/(rs)).

The argument selects T with the lcm of the retained gains included
in its cost. A common valuation above the term at a gcd and the
explicit allowance must come from two earlier incomparable greedy
multipliers. Apply this both to the upper quotients and to the
lower quotients being cancelled. See
[FiniteCofaceMirrorTrace](A211384Track22FiniteCofaceMirrorTrace.lean)
and [FiniteCofaceMirrorDescent](A211384Track22FiniteCofaceMirrorDescent.lean).
Neither alternative is excluded yet.

### Distinct sides and the binary threshold

For p ≠ q, p,q ≤ z and H ≥ 72 with the same passing and slot
conditions, suppose (2z^k)² ≤ Y. For each proper divisor i of pqz
put m′(i) = D(multiplier(i),b). Let P be the product of
gcd(m′(i),m′(j)) over ordered pairs of incomparable proper divisors.
Then P³ > 2^⌊L/100000⌋ 2^k. In fact at least two prime deletions
each require such pairs and each valuation level can be charged
to its contributing multiplier. No coprimality of pq and z is needed.
See [FiniteGreedyOriginIntervalsResult](A211384Track22FiniteGreedyOriginIntervalsResult.lean).

At a passing one-sided binary Peak with z ≥ 26, q ≥ z⁴ and
Q₂(z−1) ≤ Q₂(z), if the least prime of z is at most 63, in [79,127]
or in [223,255], then z is even and 0 < 2 tieGap Y < X. See
[FiniteReturnLogMixedResult](A211384Track22FiniteReturnLogMixedResult.lean).

After FiniteCofaceTailDescent and the core modules, run

```sh
for suffix in FiniteGreedyOriginQuad FiniteGreedyOriginQuadAllowance FiniteGreedyOriginQuadCover FiniteGreedyOriginQuadPick FiniteGreedyOriginQuadChoice FiniteGreedyOriginQuadDelta FiniteGreedyOriginQuadSource FiniteGreedyOriginQuadMeeting FiniteGreedyOriginQuadCross FiniteGreedyOriginQuadDuo FiniteGreedyOriginQuadPrice FiniteGreedyOriginQuadResult FiniteGreedyOriginRectify FiniteGreedyOriginRectifyCell FiniteGreedyOriginRectifyCover FiniteGreedyOriginRectifyPick FiniteGreedyOriginRectifyChoice FiniteGreedyOriginRectifyCross FiniteGreedyOriginRectifyDelta FiniteGreedyOriginRectifyDuo FiniteGreedyOriginRectifyResult FiniteGreedyOriginIntervals FiniteGreedyOriginIntervalsCost FiniteGreedyOriginIntervalsPairs FiniteGreedyOriginIntervalsHit FiniteGreedyOriginIntervalsCross FiniteGreedyOriginIntervalsOthers FiniteGreedyOriginIntervalsBound FiniteGreedyOriginIntervalsPay FiniteGreedyOriginIntervalsNeed FiniteGreedyOriginIntervalsSum FiniteGreedyOriginIntervalsResult FiniteReturnLogTail FiniteReturnLogWeight FiniteReturnLogTable FiniteReturnLogRound FiniteReturnLogCost FiniteReturnLogEven FiniteReturnLogTerms FiniteReturnLogFourth FiniteReturnLogMix FiniteReturnLogProject FiniteReturnLogBoth FiniteReturnLogMixedRound FiniteReturnLogMixedTable FiniteReturnLogMixedResult FiniteCofaceTailMirror FiniteCofaceTailRise FiniteCofaceMirrorMin FiniteCofaceMirrorPrice FiniteCofaceMirrorDue FiniteCofaceMirrorGcd FiniteCofaceMirrorQuot FiniteCofaceMirrorSide FiniteCofaceMirrorMeet FiniteCofaceMirrorPath FiniteCofaceMirrorTrack FiniteCofaceMirrorLayer FiniteCofaceMirrorRefund FiniteCofaceMirrorTrace FiniteCofaceMirrorDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Cancelling the common quotient before charging an intersection

Retain the repeated-side hypotheses and notation of the preceding
section. For r in T set i = z/r and, for each s in T different
from r, set x = z/(rs). Put G(u,v,y) = gcd(Q_u(y),Q_v(y)).
Without a hypothesis on shared prime powers, the factor g divides
G(p,r,pi)² times the lcm over these s of

    A(x) D(G(r,s,p²x),G(r,s,px)) lcm(lossDiv(p,r,x),lossDiv(p,s,x)).

Indeed A(rx) divides A(x) riseNum(p,r,px) lossDiv(p,r,x), and
similarly for s. Taking the gcd of the two mixed numerators keeps
only exponents above the gcd at the previous level.
See [FiniteCofaceMirrorDelta](A211384Track22FiniteCofaceMirrorDelta.lean)
and [FiniteCofaceMirrorResult](A211384Track22FiniteCofaceMirrorResult.lean).

Define E(i) = (∏_{j|i} multiplier(j))/a(i), J_p(i) = E(pi)/E(i).
These are integers. For distinct primes p,r,

    J_p(i) G(p,r,i) divides J_p(ri).

Thus g also divides G(p,r,pi)² J_r(p²i) J_p(z) times the lcm
of the A(x). The common charge is independent of the number of
other rows. See [FiniteCofaceMirrorToll](A211384Track22FiniteCofaceMirrorToll.lean).

For a passing one-sided Peak with p = q and composite z ≥ 27,
if d > 0 and d^ω(z) z^k J_p(pz) ≤ slots, at least two prime
deletions have incomparable earlier indices u with multiplier(pu)
strictly larger than multiplier(p²u). If also J_p(z) ≤ d,
each selected row shares a divisor with another selected row
where this strict inequality reverses. Here no high-slot or size
condition on H is needed. See
[FiniteGreedyOriginAssignResult](A211384Track22FiniteGreedyOriginAssignResult.lean).

### A uniform fourth-power threshold and finite six-prime supports

At any passing one-sided binary Peak with z ≥ 26 and q ≥ z⁴,

    Q₂(d) Q_z(q) ≤ a(q) for 1 < d ≤ z.

If Q₂(z−1) ≤ Q₂(z) then z is even, Q₂(z) tieGap ≤ Q₂(q)
and 0 < 2 tieGap Y < X. See
[FiniteReturnLogGridFinal](A211384Track22FiniteReturnLogGridFinal.lean)
and [FiniteReturnLogFinal](A211384Track22FiniteReturnLogFinal.lean).

Separately, for a passing one-sided binary Peak at odd z ≥ 27,
Y < 2(J+1) and at most six distinct prime factors, z has exactly
six prime factors without multiplicity. In increasing order p,r,s,t,u,v
they satisfy 5 ≤ p < 127 and v < min(pt,4p²) ≤ 63504.
This gives a finite set of possible supports, with exponents still
unbounded. See [FiniteJointLossOrbitDescent](A211384Track22FiniteJointLossOrbitDescent.lean).

After FiniteCofaceMirrorDescent and the core modules, run

```sh
for suffix in FiniteGreedyOriginRaw FiniteGreedyOriginRawUpper FiniteGreedyOriginRawChain FiniteGreedyOriginRawPay FiniteGreedyOriginRawColumn FiniteGreedyOriginRawBound FiniteGreedyOriginRawPrice FiniteGreedyOriginRawContest FiniteGreedyOriginRawSelected FiniteGreedyOriginRawLoss FiniteGreedyOriginRawEstimate FiniteGreedyOriginRawRate FiniteGreedyOriginRawResult FiniteGreedyOriginReverse FiniteGreedyOriginReverseShared FiniteGreedyOriginReversePick FiniteGreedyOriginReverseOr FiniteGreedyOriginReverseEstimate FiniteGreedyOriginReverseResult FiniteGreedyOriginDebt FiniteGreedyOriginDebtMono FiniteGreedyOriginDebtColumn FiniteGreedyOriginDebtRows FiniteGreedyOriginDebtGrowth FiniteGreedyOriginDebtPeak FiniteGreedyOriginDebtWeight FiniteGreedyOriginDebtResult FiniteGreedyOriginAssign FiniteGreedyOriginAssignStep FiniteGreedyOriginAssignTotal FiniteGreedyOriginAssignContest FiniteGreedyOriginAssignTail FiniteGreedyOriginAssignResult FiniteReturnLogLadder FiniteReturnLogSteps FiniteReturnLogCenters FiniteReturnLogCheap FiniteReturnLogBreak FiniteReturnLogBudget FiniteReturnLogHigh FiniteReturnLogRung FiniteReturnLogRungs FiniteReturnLogRungPrice FiniteReturnLogRamp FiniteReturnLogCharts FiniteReturnLogChartsHigh FiniteReturnLogInfinite FiniteReturnLogRungBound FiniteReturnLogBudgetRamp FiniteReturnLogFactorSet FiniteReturnLogChartResult FiniteReturnLogMedium FiniteReturnLogFinal FiniteReturnLogGrid FiniteReturnLogGridSmall FiniteReturnLogGridFinal FiniteJointLossOrbit FiniteJointLossOrbitJoin FiniteJointLossOrbitLeast FiniteJointLossOrbitCost FiniteJointLossOrbitSpare FiniteJointLossOrbitWidth FiniteJointLossOrbitShift FiniteJointLossOrbitBound FiniteJointLossOrbitFull FiniteJointLossOrbitDescent FiniteCofaceMirrorBound FiniteCofaceMirrorBill FiniteCofaceMirrorDebt FiniteCofaceMirrorToll FiniteCofaceMirrorExchange FiniteCofaceMirrorDelta FiniteCofaceMirrorExact FiniteCofaceMirrorResult
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Eliminating unbounded exponents for six prime factors

Consider an odd binary Peak at composite z ≥ 27 with the one-sided
hypothesis and Y < 2(J+1). Put K = Q₂(z) and B(b) = (b^1300)^8705.
If z has at most six distinct prime factors, q ≥ B(63504) and
z > B(63504)^6, the rounding test fails and there is an earlier
witness. This removes the possibility of a single prime with
unbounded exponent left by
[FiniteJointLossOrbitSpineDescent](A211384Track22FiniteJointLossOrbitSpineDescent.lean).
The thresholds are very large. See
[FiniteOrbitSix](A211384Track22FiniteOrbitSix.lean).

For a passing test at any odd binary peak under these hypotheses,
without a bound on the number of primes, take s ≥ 2^1300 with
s^8705 dividing z and s^8705 ≤ q. Then Y^27 < K^16. In particular
K³ ≤ Y⁵ forbids any such s. Here is the argument.

* Put d = ⌈2z/3⌉ and A = Q₃(d). Because X > Y² we have A > KY.
  Also packCeiling(z) ≤ A.
* At the 8704 successive centers qz/s^i, taken in decreasing order
  of i, the doubling quotient is at most K. Across the first 512
  centers, the tripling estimate gives A^513 ≤ K^512 Q_j(x),
  with j ≤ 2^303. At each step the odd multiplier j increases
  to an odd integer just above 3j/2.
* Use the remaining 8192 centers to bound each of the 303
  doublings covering Q_j(x). Each doubling quotient raised to
  8193 is at most K^8192 A^31 by a local final-block estimate.
  This only requires q and z large relative to s.
* Cancelling gives Y^4193616 < K^2483376, hence Y^27 < K^16.

See [FiniteOrbitJoin](A211384Track22FiniteOrbitJoin.lean)
and [FiniteOrbitLower](A211384Track22FiniteOrbitLower.lean).
For six primes, the opposite inequality follows from
a(⌊√z⌋)³ K² < Y³ in
[FiniteJointLossOrbitPay](A211384Track22FiniteJointLossOrbitPay.lean).

### Tracing exceptional factors to earlier greedy multipliers

For p = q, a passing one-sided test with composite z ≥ 27
and d > 0 satisfying d^ω(z) z^k ≤ d J forces at least two
selected prime deletions. On each row i either the local cost
from incomparable greedy multipliers exceeds d (z/i)^k,
or a private divisor u has multiplier(p²u) < multiplier(pu),
or a row deleting p also occurs and

    multiplier(u) < multiplier(pu),
    multiplier(p²u) multiplier(u) < multiplier(pu)².

The private divisors on separate rows are incomparable.
No high-slot hypothesis is needed. See
[FiniteGreedyOriginTollResult](A211384Track22FiniteGreedyOriginTollResult.lean).

After FiniteCofaceMirrorResult and the core modules, run

```sh
for suffix in FiniteJointLossOrbitSmall FiniteJointLossOrbitEnd FiniteJointLossOrbitLow FiniteJointLossOrbitRemain FiniteJointLossOrbitFive FiniteJointLossOrbitPay FiniteJointLossOrbitPoint FiniteJointLossOrbitHeavy FiniteJointLossOrbitCycle FiniteJointLossOrbitCycleDrop FiniteJointLossOrbitRound FiniteJointLossOrbitClose FiniteJointLossOrbitInflate FiniteJointLossOrbitLaunch FiniteJointLossOrbitExponents FiniteJointLossOrbitUniform FiniteJointLossOrbitSpine FiniteJointLossOrbitSpineDescent FiniteGreedyOriginAssignHigh FiniteGreedyOriginAssignBoth FiniteGreedyOriginToll FiniteGreedyOriginTollSupply FiniteGreedyOriginTollBlock FiniteGreedyOriginTollMass FiniteGreedyOriginTollQuad FiniteGreedyOriginTollRatio FiniteGreedyOriginTollShift FiniteGreedyOriginTollBoundary FiniteGreedyOriginTollCancel FiniteGreedyOriginTollRim FiniteGreedyOriginTollCurvature FiniteGreedyOriginTollTotal FiniteGreedyOriginTollResult FiniteOrbitChain FiniteOrbitStride FiniteOrbitScale FiniteOrbitTriple FiniteOrbitDouble FiniteOrbitBill FiniteOrbitTail FiniteOrbitJoin FiniteOrbitAccounts FiniteOrbitPrice FiniteOrbitProject FiniteOrbitLower FiniteOrbitBound FiniteOrbitSix
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### One threshold for six primes and an estimate with no support condition

For an odd binary Peak with at most six prime factors and the same
one-sided and high-slot hypotheses, the lower threshold on z beyond
27 can be removed at the expense of a larger absolute lower bound
on q. This follows from the last result and the bound binary_cap.
See [FiniteOrbitUniform](A211384Track22FiniteOrbitUniform.lean).

There is also a different argument when Q_q(z) Y < 6 Q_q(z−1).
For any binary Peak with q ≥ 2^40 and z ≥ 2^34 satisfying this
inequality, without any rounding or support hypotheses,

    Y^54 ≤ 6^27 a(2z)^10 a(⌈2z/3⌉)^17.

Indeed Q₂(i) Y² ≤ 6 a(2z) throughout q(z−1) ≤ i < qz.
Projecting to this block bounds the cost of 27 doublings. They
cover 17 triplings starting at a suitable multiple of any d with
1 < d ≤ z. Taking d = ⌈2z/3⌉ gives the estimate.
For z ≥ 6^81 it implies Y^11 < a(2z)^3.
See [FiniteOrbitTransfer](A211384Track22FiniteOrbitTransfer.lean)
and [FiniteOrbitExponent](A211384Track22FiniteOrbitExponent.lean).

### Seven primes

Suppose an odd binary Peak passes with z ≥ 27, one-sidedness,
Y < 2(J+1) and seven distinct primes. If Y^11 < a(2z)^3, then
3 does not divide z and all seven primes are at most 2^109.
In fact the largest is below twice the sixth power of the least
by [FiniteJointLossOrbitFullLarge](A211384Track22FiniteJointLossOrbitFullLarge.lean).
If every prime were at least 2^18, pair r,s at x = z/(rs).
The lcm of a(2rx), a(2sx) is at most Y Q₃(2x). Also Q₃(2x)^21 ≤ Y.
Assign the factors of the lcm to the seven rows and multiply the
pair bounds to contradict the strict inequality.
See [FiniteOrbitRange](A211384Track22FiniteOrbitRange.lean).

If 5 does not divide z and q ≥ orbitSevenCut(2^109), we get
6 Q_q(z−1) ≤ Q_q(z) Y. This uses the upper bound
a(⌊√z⌋) K³ < Y⁵ when all seven primes are at least seven in
[FiniteJointLossOrbitComplete](A211384Track22FiniteJointLossOrbitComplete.lean).
Consequently spanGridFactor(m) z ≤ q^m for any positive m
gives descent by [FiniteOrbitSevenCut](A211384Track22FiniteOrbitSevenCut.lean).

### Two restrictions on the earlier multipliers

At a passing one-sided Peak with p = q, composite z ≥ 129,
Y < 2(J+1) and jointBits z ≥ 72, set b = originRateCut z,
d = originRate z. At least two deletions i = z/r with r ≠ p
have pairwise coprime factors V_i > d r^b. Each V_i divides
lossDiv(p,p,i) times the square of originIntersection, which
divides a product of gcds of greedy multipliers at incomparable
divisors from different rows. See
[FiniteGreedyOriginVoucherTrace](A211384Track22FiniteGreedyOriginVoucherTrace.lean).

For any stripping function D as in OriginStrip, there is also
a strongly connected family of at least two non-p deletions.
Each edge i to j carries a factor greater than d (z/j)^b dividing
both δ(a(pj),a(pi))² and lossDiv(p,p,j) originOrbitCost(D,p,i,j)².
Factors at different targets are coprime. The earlier indices
in the cost satisfy u | pj, u ∤ pi, v | p²i, v ∤ pi.
See [FiniteGreedyOriginOrbitCycle](A211384Track22FiniteGreedyOriginOrbitCycle.lean).

Separately, at a passing one-sided binary peak with z ≥ 26,
q ≥ z³ and least prime at most three, the bound Q₂(i) Q_z(q) ≤ a(q)
holds for 1 < i ≤ z if ω(z) ≥ 22 or 8ω(z)+1 ≤ ⌊log₂ z⌋.
This includes z ≥ 2^169. In that range least prime three implies
Q₂(z) < Q₂(z−1). See
[FiniteReturnOctaveResult](A211384Track22FiniteReturnOctaveResult.lean).

After FiniteOrbitSix and the core modules, run

```sh
for suffix in FiniteGreedyOriginBranch FiniteGreedyOriginBranchBounds FiniteGreedyOriginBranchCharge FiniteGreedyOriginBranchMass FiniteGreedyOriginBranchLeaf FiniteGreedyOriginBranchCompare FiniteGreedyOriginBranchChoose FiniteGreedyOriginBranchRatio FiniteGreedyOriginBranchCancel FiniteGreedyOriginBranchCurve FiniteGreedyOriginBranchTolls FiniteGreedyOriginBranchResult FiniteGreedyOriginCapTwo FiniteGreedyOriginCapCover FiniteGreedyOriginCapMargin FiniteGreedyOriginCapCore FiniteGreedyOriginCapChoose FiniteGreedyOriginCapBudget FiniteGreedyOriginCapPeak FiniteJointLossOrbitHept FiniteJointLossOrbitCharge FiniteJointLossOrbitSupply FiniteJointLossOrbitSeven FiniteJointLossOrbitSave FiniteJointLossOrbitPut FiniteJointLossOrbitUpper FiniteJointLossOrbitTeens FiniteJointLossOrbitCenter FiniteJointLossOrbitQuads FiniteJointLossOrbitLine FiniteJointLossOrbitWide FiniteJointLossOrbitCloseSeven FiniteJointLossOrbitComplete FiniteGreedyOriginEdge FiniteGreedyOriginEdgePast FiniteGreedyOriginEdgeFactor FiniteGreedyOriginEdgeChange FiniteGreedyOriginEdgeCharges FiniteGreedyOriginEdgeShift FiniteGreedyOriginEdgeFall FiniteGreedyOriginEdgeTotal FiniteReturnOctave FiniteReturnOctaveList FiniteReturnOctaveGrowth FiniteReturnOctaveCost FiniteReturnOctaveGradient FiniteReturnOctaveSort FiniteReturnOctaveCount FiniteReturnOctaveSum FiniteReturnOctaveCases FiniteReturnOctaveThreshold FiniteReturnOctaveCubic FiniteReturnOctaveResult FiniteJointLossOrbitFullThree FiniteJointLossOrbitFullSort FiniteJointLossOrbitFullCost FiniteJointLossOrbitFullLast FiniteJointLossOrbitFullLarge FiniteGreedyOriginVoucher FiniteGreedyOriginVoucherRoute FiniteGreedyOriginVoucherAcross FiniteGreedyOriginVoucherCost FiniteGreedyOriginVoucherSelect FiniteGreedyOriginVoucherTrace FiniteGreedyOriginOutside FiniteGreedyOriginOutsideRoute FiniteGreedyOriginOutsidePairs FiniteGreedyOriginOutsideCharge FiniteGreedyOriginOutsideBill FiniteGreedyOriginOutsideDepth FiniteGreedyOriginOrbit FiniteGreedyOriginOrbitPart FiniteGreedyOriginOrbitValue FiniteGreedyOriginOrbitBill FiniteGreedyOriginOrbitBound FiniteGreedyOriginOrbitWitness FiniteGreedyOriginOrbitCycle FiniteOrbitUniform FiniteOrbitSeven FiniteOrbitFan FiniteOrbitTriples FiniteOrbitTrade FiniteOrbitTransfer FiniteOrbitExponent FiniteOrbitPair FiniteOrbitAverage FiniteOrbitPaid FiniteOrbitLCM FiniteOrbitRough FiniteOrbitRange FiniteOrbitSevenCut
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### An absolute threshold for all odd supports with at most seven primes

Let z ≥ 27 be odd and composite, and suppose it has at most seven
distinct prime factors. At a binary Peak with the one-sided
condition at Y+2 and Y < 2(J+1), if q ≥ orbitBound then we have
both FailedComposite and Earlier. There is no condition on the
relative sizes of q and z, the least prime factor or the exponents.
The threshold is explicit but very large.
See [FiniteOrbitDescent](A211384Track22FiniteOrbitDescent.lean).

For the binary-side drop, fix t ≥ 3. If at most k prime divisors
of z are at least t, then q ≥ spanGridThreshold(k,t) forces the
drop on the odd side. The gap argument needs only the number of
large primes to bound both the number of occupied intervals and
the number of quotients moved below the chosen cutoff.
See [FiniteOrbitOther](A211384Track22FiniteOrbitOther.lean).

For seven primes on the odd-side drop, the previous argument gives
Y^11 < a(2z)^3 when z ≥ 6^81 and q ≥ 2^40. Now even when 5 divides z,
a(⌊√z⌋) K³ < Y⁵, and there is a prime below 255. The largest is
at most 2·255^6. The repeated-power estimate bounds z and hence q.
See [FiniteJointLossOrbitFullAll](A211384Track22FiniteJointLossOrbitFullAll.lean)
and [FiniteOrbitFull](A211384Track22FiniteOrbitFull.lean).
For q = 3 and at most six primes, the large drop on the binary
side is also impossible by
[FiniteJointLossMildThree](A211384Track22FiniteJointLossMildThree.lean).

### Forcing a single earlier modulus

For any passing one-sided Peak with z ≥ 27 and Y < 2(J+1), if
min(p,q) ≥ 16(4k+16)² then some z ≤ d ≤ 3(z−1) satisfies

    ω(d) > k,    Y^(k+2) < M(d),    a(d) ≤ d M(d).

Use the previous interval comparison to force a modulus greater
than Y^(2k+6). If that step has few primes, the deletion by two
must be large. Apply the first-crossing argument a second time below
the half-index. See [FiniteOrbitRequired](A211384Track22FiniteOrbitRequired.lean).
Writing L = ⌊log₂(z−1)⌋, H = ⌊log₂ L⌋+1, we get for H ≥ 40

    min(p,q) < 16(4⌊30(L+2)/H⌋+16)².

This uses the uniform count of prime divisors in the same interval.
See [FiniteOrbitWidth](A211384Track22FiniteOrbitWidth.lean).

### Prime powers along edges of the repeated-side family

In the preceding strongly connected family for p = q, if t^k divides
the factor on the edge i to j with k positive and t prime, some
w > 0 satisfies t^w > originRateCut(z) and k ≤ 4(⌊log₂ z⌋+3)w.
Either two incomparable earlier greedy multipliers have this common
power, or it divides multiplier(pu) at some u dividing j but not i,
and lossDiv(p,p,v) for every u | v | j. In the latter case
Q_p(v) < Q_p(pv) along the whole interval. See
[FiniteGreedyOriginOrbitTrace](A211384Track22FiniteGreedyOriginOrbitTrace.lean).

For every non-p prime deletion i, some other such deletion j also
has originOrbitAllowance(p,z,i,j) greater than d (z/j)^b with
the previous d and b. The allowance uses four sets of earlier
multipliers at the two omitted primes and the two consecutive
powers of p. Failure gives descent by
[FiniteGreedyOriginOrbitResult](A211384Track22FiniteGreedyOriginOrbitResult.lean).

After FiniteOrbitSevenCut and the core modules, run

```sh
for suffix in FiniteJointLossOrbitFullFive FiniteJointLossOrbitFullShift FiniteJointLossOrbitFullStack FiniteJointLossOrbitFullSplit FiniteJointLossOrbitFull47 FiniteJointLossOrbitFull29 FiniteJointLossOrbitFull5High FiniteJointLossOrbitFullTwins FiniteJointLossOrbitFullTop FiniteJointLossOrbitFullDirect FiniteJointLossOrbitFull5Low FiniteJointLossOrbitFullAll FiniteJointLossOrbitFullLeast FiniteJointLossMild FiniteJointLossMildClose FiniteJointLossMildCover FiniteJointLossMildStack FiniteJointLossMildPair FiniteJointLossMildBind FiniteJointLossMildMoves FiniteJointLossMildFit FiniteJointLossMildTotal FiniteJointLossMildThree FiniteGreedyOriginOrbitScale FiniteGreedyOriginOrbitLift FiniteGreedyOriginOrbitSupply FiniteGreedyOriginOrbitClash FiniteGreedyOriginOrbitTrace FiniteGreedyOriginOrbitHot FiniteGreedyOriginOrbitJunction FiniteGreedyOriginOrbitMixed FiniteGreedyOriginOrbitRoute FiniteGreedyOriginOrbitSigned FiniteGreedyOriginOrbitInside FiniteGreedyOriginOrbitInterval FiniteGreedyOriginOrbitEarlier FiniteGreedyOriginOrbitDelete FiniteGreedyOriginOrbitTriple FiniteGreedyOriginOrbitCompare FiniteGreedyOriginOrbitFaces FiniteGreedyOriginOrbitBalance FiniteGreedyOriginOrbitBounds FiniteGreedyOriginOrbitDistinct FiniteGreedyOriginOrbitResult FiniteOrbitCount FiniteOrbitSplit FiniteOrbitFloor FiniteOrbitBinary FiniteOrbitOther FiniteOrbitFull FiniteOrbitDescent FiniteOrbitHalf FiniteOrbitWindow FiniteOrbitInterval FiniteOrbitWidth FiniteOrbitRecord FiniteOrbitSelect FiniteOrbitRequired
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Smaller slot counts and simultaneous estimates for F

Let w = z−1, Y = a(w), J = slots. Suppose the one-sided test at
Y+2 passes at a Peak with z ≥ 27. For any t ≥ 2 satisfying

    Y ≤ ⌊J/5⌋^t,    min(p,q) ≥ 16(t(2k+7))²,

the previous single-index conclusion still holds. Namely there
is a d with z ≤ d ≤ 3w, ω(d) > k, Y^(k+2) < M(d) and a(d) ≤ d M(d).
Apply the accumulated quotient estimate at u = 5 min(⌊J/5⌋,⌊Y/5⌋).
See [FiniteOrbitGainSlots](A211384Track22FiniteOrbitGainSlots.lean).

Assume now p,q ≥ 60. For any b > 0 with 5b ≤ min(J,Y), choose one
orientation of the sides. For **all** z = rx with r > 1 and t such
that qx ≤ 2^t w we have

    F_q(r) gcd(a(qx),a(z)) (bY)^t ≤ a(3w)^t Y.

In this same orientation F_q(r) > b^(i+1) if 2(i+2) ≤ p and
4(i+2)²r ≤ q. Also F_q(r) > b^(is+1) if p = 2i+1, i > 0 and
2(p−1)(i+1)2^s r ≤ q. To prove the upper bound, double w until
first covering qx. All intermediate indices fit below pqz/20.
Use the earlier doubling bound at each step and retain the exact
cancelled divisor. Incompatibility in both orientations suffices
for descent at composite z. See [OrbitPrice](A211384Track22OrbitPrice.lean)
and [FiniteOrbitPriceDescent](A211384Track22FiniteOrbitPriceDescent.lean).

### Small side primes and a subquartic binary threshold

Under the same one-sided and passing assumptions with Y < 2(J+1),
p = q = 3 implies at least eight distinct prime divisors of z.
See [FiniteGreedyOriginSeptResult](A211384Track22FiniteGreedyOriginSeptResult.lean).
For p = 2, q = 5 and odd z with at most six prime divisors the
binary drop Y Q₂(z) < 6 Q₂(w) is impossible. For arbitrary q ≥ 5
that drop implies Y⁵ < 14 a(qz). See
[FiniteJointLossMild5Descent](A211384Track22FiniteJointLossMild5Descent.lean).

For p = 2, z ≥ 26 and a passing one-sided proposal at any positive
integer, z^161 ≤ q^41 implies Q₂(d) Q_z(q) ≤ a(q) for every 1 < d ≤ z.
At a Widest Peak this forces Q₂(z) < Q₂(w) if z is odd or has at most
two distinct prime divisors. See [FiniteReturnBandAll](A211384Track22FiniteReturnBandAll.lean)
and [FiniteReturnBandResult](A211384Track22FiniteReturnBandResult.lean).

After FiniteOrbitRequired and the core modules, run

```sh
for suffix in FiniteJointLossMildLift FiniteJointLossMild5 FiniteJointLossMild5Bridge FiniteJointLossMild5Twin FiniteJointLossMild5Line FiniteJointLossMild5Choice FiniteJointLossMild5High FiniteJointLossMild5Triple FiniteJointLossMild5Join FiniteJointLossMild5Pay FiniteJointLossMild5All FiniteJointLossMild5Descent FiniteGreedyOriginSeptPrime FiniteGreedyOriginSeptPair FiniteGreedyOriginSeptLift FiniteGreedyOriginSeptResult FiniteReturnBandSplit FiniteReturnBandCount FiniteReturnBandPrice FiniteReturnBandPower FiniteReturnBandCases FiniteReturnBandOdd FiniteReturnBandPrimes FiniteReturnBandLow FiniteReturnBandStrict FiniteReturnBandEven FiniteReturnBandLowEven FiniteReturnBandAll FiniteReturnBandResult FiniteOrbitGain FiniteOrbitGainRate FiniteOrbitGainSlots FiniteOrbitPriceDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### The base jump repeats without either rounding hypothesis

At any Peak, choose 0 < w < z and write X = a(z), U = a(w).
If c ≥ 1, 8(c+1)² ≤ min(p,q) and 4(c+1)(z−w) ≤ w, then

    X a(cw) < U a((c+1)w).

Cover pz and qz by multiples u,v of (c+1)w with u odd and
c(uv(c+1)w + 2w) ≤ pqz. The earlier product inequality bounds
a(pz) a(qz) by a(uv(c+1)w) a((c+1)w). Round uv(c+1)w up to
an odd multiple of w. The earlier comparison at that multiple
and the strict decrease give the claim. See [OrbitStep](A211384Track22OrbitStep.lean)
and [FiniteOrbitLocalPower](A211384Track22FiniteOrbitLocalPower.lean).

Take 32i² ≤ min(p,q), 8i(z−w) ≤ w and i ≥ 3. Let k bound ω(d) for
w < d ≤ 3w, and let J count the indices d in (w,z] with a(d−1)² ≤ a(d).
Applying the comparison from iw to 2iw and bounding the resulting
doubling quotient gives

    X^(i+1) < U^i a(3w) ≤ U^(i+2k+8),    2^J (i+1) < i+2k+8.

In particular X < U² when i = 2k+6. See
[FiniteOrbitLocalCount](A211384Track22FiniteOrbitLocalCount.lean).
For w = z−1 and z ≥ 257, X < U² already follows from
32(2⌊log₂ w⌋+6)² ≤ min(p,q). See
[FiniteOrbitRoundLog](A211384Track22FiniteOrbitRoundLog.lean).
A sharper weighted bound in [FiniteOrbitShareCap](A211384Track22FiniteOrbitShareCap.lean)
counts the half-index separately. For each d = rx with r its least
prime, charge one unit for every other prime s in x. Lower this to
1/t if x/s > 1 and 3 rungStretch(r,t) ≤ rs. If the total at any d
is at most K/t and at d = 2x > 2w at most B/t then X < U² when
K+B+3t ≤ it. Here t is any positive integer.

### Growth before and after one exceptional factor

Retain w, X, U and the size conditions on i,p,q, allowing i ≥ 2.
For z = rx and m ≥ 0, if 2^m 2iw ≤ qx+iw then

    X^(im+i−2) ≤ U^(im+i−2) F_q(r).

If 2^m(qx+3iw) ≤ qz+iw, then with T = Q_q(z)/F_q(r),

    X^(im) gcd(a(qx),X) ≤ U^(im) T X.

See [FiniteOrbitLocalFactor](A211384Track22FiniteOrbitLocalFactor.lean)
and [FiniteOrbitLocalAfter](A211384Track22FiniteOrbitLocalAfter.lean).
Both hold in either orientation.

At a passing one-sided Peak with z ≥ 27, Y = a(z−1) < 2(slots+1)
and w = z−1, let B be the product of earlier multipliers at qj
over proper positive divisors j of z for which a(qj) does not
divide lcm(a(qx),X). For **every** deletion r ≥ 3,

    Y^(i−2) gcd(a(qx),X) ≤ B.

For r = 2 take i ≥ 3, 32(2i)² ≤ min(p,q), 16i ≤ w. If qx is an odd
multiple of any d in [iw,2iw], we have Y^(i−3) gcd(a(qx),X) ≤ B.
At composite z failure gives an earlier composite unit step by
[FiniteOrbitLocalThird](A211384Track22FiniteOrbitLocalThird.lean)
or [FiniteOrbitLocalBinaryDescent](A211384Track22FiniteOrbitLocalBinaryDescent.lean).

### Small sides with six or seven primes

Retain the passing, one-sided and high-slot conditions.
If p = q and ω(z) ≤ 7 then p ≥ 13, some prime divisor of z is
smaller than p, and 5 does not divide z. See
[FiniteGreedyOriginElevenResult](A211384Track22FiniteGreedyOriginElevenResult.lean)
and [FiniteGreedyOriginFiveResult](A211384Track22FiniteGreedyOriginFiveResult.lean).
For p = 2, q = 7 and odd z with ω(z) ≤ 6 the drop
Y Q₂(z) < 6 Q₂(z−1) is impossible. The same is true for q ≥ 7
when ω(z) = 6 and all six primes are at least q. See
[FiniteJointLossMild7Descent](A211384Track22FiniteJointLossMild7Descent.lean).

After FiniteOrbitPriceDescent and the core modules, run

```sh
for suffix in FiniteJointLossMild7 FiniteJointLossMild7Low FiniteJointLossMild7Axis FiniteJointLossMild7Cover FiniteJointLossMild7Point FiniteJointLossMild7Near FiniteJointLossMild7Swap FiniteJointLossMild7Exact FiniteJointLossMild7Total FiniteJointLossMild7Upper FiniteJointLossMild7Descent FiniteGreedyOriginSeptDouble FiniteGreedyOriginSeptBoost FiniteGreedyOriginSeptPrice FiniteGreedyOriginSeptLiftedBound FiniteGreedyOriginSeptChain FiniteGreedyOriginSeptChainFloor FiniteGreedyOriginSeptChainAt FiniteGreedyOriginSeptSeven FiniteGreedyOriginSeptDescent FiniteGreedyOriginElevenUpper FiniteGreedyOriginElevenChain FiniteGreedyOriginElevenLifted FiniteGreedyOriginElevenPair FiniteGreedyOriginElevenResult FiniteGreedyOriginFiveRoom FiniteGreedyOriginFiveSpan FiniteGreedyOriginFiveTriple FiniteGreedyOriginFiveLimit FiniteGreedyOriginFiveResult FiniteOrbitDivide FiniteOrbitShareCost FiniteOrbitRoundFit FiniteOrbitRoundStep FiniteOrbitRoundPower FiniteOrbitRoundTop FiniteOrbitRoundBound FiniteOrbitRoundSquare FiniteOrbitRoundLog FiniteOrbitShareWeight FiniteOrbitShareWindow FiniteOrbitShareHalf FiniteOrbitShareCap FiniteOrbitShareSupport FiniteOrbitLocalFit FiniteOrbitLocalPower FiniteOrbitLocalTop FiniteOrbitLocalTriple FiniteOrbitLocalCount FiniteOrbitLocalRepeat FiniteOrbitLocalFactor FiniteOrbitLocalAfter FiniteOrbitLocalRest FiniteOrbitLocalThird FiniteOrbitLocalBand FiniteOrbitLocalBinary FiniteOrbitLocalBinaryTrim FiniteOrbitLocalBinaryDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two close prime divisors forced by an even jump

For x > 1, if M(2x) > a(2x−1)² then x has odd prime divisors s,r
with s < r < 2s and r² < 2x. Otherwise the intervals [x/r,2x/r]
over odd prime divisors have disjoint interiors. Multiplying the
doubling quotients then costs at most a(2x−1), on top of a(x).
See [FiniteOrbitSpanMust](A211384Track22FiniteOrbitSpanMust.lean)
and [FiniteOrbitSpanSize](A211384Track22FiniteOrbitSpanSize.lean).

At a Peak with z ≥ 27, assume both rounding tests at Y+2 and
Y < 2(slots+1), with Y = a(z−1). For i ≥ 2 with
32(4i)² ≤ min(p,q), 32i ≤ z−1 and 192⌊√z⌋i ≤ q, every proper
divisor x of z satisfies

    Y^(i−2) gcd(a(qx),a(z)) ≤ trimFuel q z x.

For z = 2x the pair above bounds Q₂(d) by Q₂(qx)^4 for
24rd ≤ qx. Apply this at d = 4i(z−1). This completes the
even case of the estimate in
[FiniteOrbitSpanUniform](A211384Track22FiniteOrbitSpanUniform.lean).
The variants in [FiniteOrbitSpanUse](A211384Track22FiniteOrbitSpanUse.lean)
and [FiniteOrbitSpanEqual](A211384Track22FiniteOrbitSpanEqual.lean)
replace the square root by a smaller cutoff with extra hypotheses.

### Further restrictions with few prime divisors

With the same assumptions on the Peak and rounding tests, p = q
and fewer than eight distinct prime divisors of z force p ≥ 23.
See [FiniteGreedyOriginNineteenResult](A211384Track22FiniteGreedyOriginNineteenResult.lean).
For (p,q) = (2,11) with z odd, Q₂(z)Y < 6Q₂(z−1) forces at
least seven distinct prime divisors of z. See
[FiniteJointLossMild11Descent](A211384Track22FiniteJointLossMild11Descent.lean).
These are conditional restrictions. The general descent remains open.

After FiniteOrbitLocalBinaryDescent and the core modules, run

```sh
for suffix in FiniteJointLossMild11 FiniteJointLossMild11Row FiniteJointLossMild11Cost FiniteJointLossMild11Upper FiniteJointLossMild11Pay FiniteJointLossMild11Rise FiniteJointLossMild11Descent FiniteGreedyOriginSevenPack FiniteGreedyOriginSevenLocal FiniteGreedyOriginSevenTriple FiniteGreedyOriginSevenSupport FiniteGreedyOriginSevenBalances FiniteGreedyOriginSevenProof FiniteGreedyOriginSevenTripleFit FiniteGreedyOriginSevenPrimeFit FiniteGreedyOriginSevenExceptions FiniteGreedyOriginSevenClasses FiniteGreedyOriginSevenFit FiniteGreedyOriginSevenResult FiniteGreedyOriginOddShort FiniteGreedyOriginThirteenLimit FiniteGreedyOriginThirteenChain FiniteGreedyOriginSeventeenChain FiniteGreedyOriginNineteenLimit FiniteGreedyOriginNineteenChain FiniteGreedyOriginNineteenCover FiniteGreedyOriginNineteenResult FiniteOrbitSpanPair FiniteOrbitSpanMust FiniteOrbitSpanSize FiniteOrbitSpanFull FiniteOrbitSpanUniform FiniteOrbitSpanSmall FiniteOrbitSpanClose FiniteOrbitSpanUse FiniteOrbitSpanEqual
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Linear thresholds at unequal primes

Put w = z−1, Y = a(w), X = a(z). At any Peak with z ≥ 27 take

    i ≥ 2,    6i ≤ min(p+2,w),    4(p−1)i ≤ q.

Then X^(i+1) < Y^i a(3w). Choose an odd s with pz ≤ sw and
sc ≤ (p−1)(c+1) for each i ≤ c < 2i. Compare Q_s(w) with
Q_p(qz) by rounding qz up to an odd multiple of (c+1)w.
This gives X a(cw) < Y a((c+1)w). Multiply and apply the
peak bound Q₂(iw) X < a(3w). See
[OrbitStride](A211384Track22OrbitStride.lean),
[OrbitStrideOdd](A211384Track22OrbitStrideOdd.lean) and
[OrbitStrideAbove](A211384Track22OrbitStrideAbove.lean).

In particular if z ≥ 257, L = ⌊log₂ w⌋, p ≥ 12L+34 and
q ≥ 4(p−1)(2L+6), then X < Y². When z is composite, the
one-sided condition at Y+2 and Y < 2(slots+1) give descent by
[FiniteOrbitStrideLog](A211384Track22FiniteOrbitStrideLog.lean).

### Charging the jump to the smaller side

Write z = rx. For any Peak and c ≥ 1, d > 1 with cr < p and
2c(pz+d) ≤ (p−cr)qz we have Q_c(d) X < a(px), hence Q_c(d) < F_p(r).
Take the common index px and the exact multiplier r on the first
side. Only the second side needs rounding. See
[OrbitFixed](A211384Track22OrbitFixed.lean).

Under the size conditions on i above, 2r < p implies
X^i < Y^i F_p(r). Thus if both tests pass at Y+2 and
Y < 2(slots+1), we get Y^i < F_p(r). Take a nonempty family D of
divisors 1 < r < p/2 with pairwise lcm above p. For z ≤ 2^n and
lcm(1,...,b)^n Y^(|D|−1) ≤ Y^i, there are at least |D| pairwise
incomparable proper divisors j of z with multiplier(pj) > b and
a(pj) not dividing X. See
[FiniteOrbitStrideHigh](A211384Track22FiniteOrbitStrideHigh.lean)
and [FiniteOrbitStrideWidth](A211384Track22FiniteOrbitStrideWidth.lean).

### Small gaps and repeated primes

For p = 2 at a passing one-sided Peak with z ≥ 26, any one of the
four inequalities in ReturnGap forces one slot, a reset at 2qz and
interior(2,z) ≤ 2Q₂(w). At equality Q₂(w)(interior(q,z)+1) < a(2q).
See [FiniteReturnBillResult](A211384Track22FiniteReturnBillResult.lean).
For p = q, z ≥ 27 and Y < 2(slots+1), if both tests pass and z has
fewer than eight distinct prime factors, at least two of them are
strictly below p. See
[FiniteGreedyOriginWideSecond](A211384Track22FiniteGreedyOriginWideSecond.lean).
The unrestricted descent remains open.

After FiniteOrbitSpanEqual and the core modules, run

```sh
for suffix in FiniteReturnBill FiniteReturnBillTerms FiniteReturnBillDrop FiniteReturnBillTight FiniteReturnBillCost FiniteReturnBillRate FiniteReturnBillFull FiniteReturnBillGaps FiniteReturnBillDouble FiniteReturnBillSlots FiniteReturnBillResult FiniteGreedyOriginWideFit FiniteGreedyOriginWidePrice FiniteGreedyOriginWidePack FiniteGreedyOriginWideSecond FiniteOrbitStrideBound FiniteOrbitStrideLog FiniteOrbitStrideHigh FiniteOrbitStridePrivate FiniteOrbitStrideWidth
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Simultaneous bounds on missing quotients

At any Peak write U = Q_p(z), V = Q_q(z), J = slots. For a finite
set D of odd divisors of z put R = ∏ r over D, h = |D| and

    B_p = ∏ Q_r(pz/r),    A = ∏ Q_r(z/r),
    C_p = U / gcd(U,lcm_{r∈D}(U/F_p(r))).

C_p divides every F_p(r). If k > 0 and R^k < q then

    B_p^k < V,    U^k < C_p^k V.

Indeed transport the quotients one by one to pz and multiply
them there. The product is bounded by Q_R(pz) and its kth
power by Q_{R^k}(pz). Use the decrease on the q side.
In particular for p = q we get U^(k−1) < C_p^k.
See [FiniteOrbitCenterJoint](A211384Track22FiniteOrbitCenterJoint.lean)
and [FiniteOrbitCenterTotal](A211384Track22FiniteOrbitCenterTotal.lean).
If z is even the same conclusions hold for D with 2 added when
2^k(R^k+1) < q. See [FiniteOrbitCenterEven](A211384Track22FiniteOrbitCenterEven.lean).

For nonempty D let m = lcm D, H = lcm(1,...,b)^(1+⌊log₂(pz)⌋).
Then C_p divides F_p(m) H unless a prime power above b occurs in
two incomparable earlier multipliers as in OrbitMeeting. For each
prime choose the least index contributing above the valuation at
p(z/m). If it fails to divide some p(z/r) a second contributing
index for that r must be incomparable. This uses just one H for
the entire family. See [FiniteOrbitCenterSmall](A211384Track22FiniteOrbitCenterSmall.lean).
The intersection factor can still be large.

### A joint slot test

For an odd prime r in D, different from p with x = z/r > 1,

    J Q_r(x) < Q_r(px) gcd(Q_p(qx),Q_r(qx)).

If all members satisfy these restrictions and R^k < min(p,q), then
(J^h A)^k < UV. In particular for composite z ≥ 27 with one-sidedness
and Y < 2(J+1), the inequality 3^(hk) UV ≤ Y^(2hk) gives descent
by [FiniteOrbitCenterDescent](A211384Track22FiniteOrbitCenterDescent.lean).
If none of the pairs (pqx,rqx) has a MirrorClash above b, then
(J^h A)^k < V lcm(1,...,b)^((1+⌊log₂(pqz)⌋)hk) assuming only R^k < q.
See [FiniteOrbitCenterBudget](A211384Track22FiniteOrbitCenterBudget.lean).

### Repeated sides and six primes on the binary side

At a passing one-sided Peak with z ≥ 27, Y < 2(J+1) and p = q,
set E = ∏ (⌊p/r⌋+1) over primes r dividing z below p.
If ω(z) ≤ 7 then p+1 ≤ 2E+5.
For arbitrary support and i > 0, if 8i ≤ z−1, 32i² ≤ p and
E 2^j (p+3i) ≤ p² then ω(z) > 2ij+3.
See [FiniteGreedyOriginWideBound](A211384Track22FiniteGreedyOriginWideBound.lean)
and [FiniteGreedyOriginWideLimit](A211384Track22FiniteGreedyOriginWideLimit.lean).
For a binary Peak with the same test and slot assumptions, odd z
with at most six primes and Y Q₂(z) < 6 Q₂(z−1), we have q ≥ 13
and at least two prime factors below q. See
[FiniteJointLossMildGapNext](A211384Track22FiniteJointLossMildGapNext.lean).
These restrictions leave the full descent open.

After FiniteOrbitStrideWidth and the core modules, run

```sh
for suffix in FiniteGreedyOriginWideStep FiniteGreedyOriginWideRound FiniteGreedyOriginWideRun FiniteGreedyOriginWideAcross FiniteGreedyOriginWideBoost FiniteGreedyOriginWideAll FiniteGreedyOriginWideHalf FiniteGreedyOriginWideHalfResult FiniteGreedyOriginWideCeiling FiniteGreedyOriginWideBound FiniteGreedyOriginWideSchedule FiniteGreedyOriginWideResidual FiniteGreedyOriginWideCharge FiniteGreedyOriginWideCount FiniteGreedyOriginWideOutside FiniteGreedyOriginWideGlobal FiniteGreedyOriginWideArithmetic FiniteGreedyOriginWideLimit FiniteJointLossMildGapWide FiniteJointLossMildGapNext FiniteJointLossMildGapArithmetic FiniteJointLossMildGapPair FiniteJointLossMildGapTwo FiniteJointLossMildGapHold FiniteJointLossMildGapProd FiniteJointLossMildGapHigh FiniteOrbitCenterPower FiniteOrbitCenterGap FiniteOrbitCenterCommon FiniteOrbitCenterLoss FiniteOrbitCenterProduct FiniteOrbitCenterJoint FiniteOrbitCenterTotal FiniteOrbitCenterFee FiniteOrbitCenterGcd FiniteOrbitCenterSingle FiniteOrbitCenterBudget FiniteOrbitCenterBoth FiniteOrbitCenterDescent FiniteOrbitCenterMixed FiniteOrbitCenterEven FiniteOrbitCenterSource FiniteOrbitCenterMeet FiniteOrbitCenterSmall FiniteOrbitCenterIntersection
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Limitation of the intersection test

The sufficient condition of orbit_center_meeting cannot hold.
With the notation above, if (∏ r)^k < q for odd divisors r of z
and k > 0, the single divisor m = lcm D gives

    U^k < F_p(m)^k V.

For p = q this already implies U^(k−1) < F_p(m)^k before
any allowance for small primes. See
[FiniteOrbitCenterBlocked](A211384Track22FiniteOrbitCenterBlocked.lean).

### Three earlier terms at a repeated prime

Assume a passing one-sided Peak at z = rsx ≥ 27 with p = q,
Y < 2(J+1), X = a(z), Y = a(z−1). Put G(i,j,t) = gcd(Q_i(t),Q_j(t))
and take R to be the lcm of

    G(r,p,psx),    G(s,p,prx),    G(s,r,p²x).

Assume 1 < r < s, 3s ≤ p ≤ x and OriginTriangleFit p r s.
For i > 0 with 24i² ≤ p we have

    X^(2i+1) a(px) < 28 R² Y^(2i),    Y^(3i+2) < R².

In the product of a(pz), a(p²sx) and a(p²rx) keep the common gcd
when charging their lcm against M(p²z). At each prime the median
of the three valuations in G, together with a(px), contributes to
this common divisor. After cancellation at most R² remains.
The greedy recurrence gives a factor (X/Y)^i for each of the
last two terms relative to a(pz). See
[FiniteOrbitRangeStrong](A211384Track22FiniteOrbitRangeStrong.lean)
and [FiniteOrbitRangeTop](A211384Track22FiniteOrbitRangeTop.lean).

For prime r,s, if lcm(1,...,b)^(2(⌊log₂(p²x)⌋+2)) ≤ Y^(3i+2),
one of the three cells has a prime power above b dividing both
quotients and two earlier greedy multipliers at incomparable indices.
See [FiniteOrbitRangeDescent](A211384Track22FiniteOrbitRangeDescent.lean).
For p < 37 and at most seven distinct primes in z, the weaker
condition 36 lcm(1,...,b)^(3(⌊log₂(p²z)⌋+2)) ≤ Y also forces
an earlier collision, without a prescribed r,s. See
[FiniteGreedyOriginWideTriangleClash](A211384Track22FiniteGreedyOriginWideTriangleClash.lean).

### Six primes including five

For p = 2 and arbitrary q, assume a passing one-sided Peak with
odd z ≥ 27, Y < 2(J+1), 5 dividing z and at most six distinct
primes dividing z. Then the set of primes is exactly
{5,7,11,13,17,19}. See
[FiniteJointLossMildFoldExact](A211384Track22FiniteJointLossMildFoldExact.lean).
The multiplicities and the general descent remain open.

After FiniteOrbitCenterIntersection and the core modules, run

```sh
for suffix in FiniteJointLossMildFold FiniteJointLossMildFoldMid FiniteJointLossMildFoldHigh FiniteJointLossMildFoldPair FiniteJointLossMildFoldFirst FiniteJointLossMildFoldSecond FiniteJointLossMildFoldCut FiniteJointLossMildFoldCases FiniteJointLossMildFoldExtra FiniteJointLossMildFoldTotal FiniteJointLossMildFoldRows FiniteJointLossMildFoldProd FiniteJointLossMildFoldSmall FiniteJointLossMildFoldEleven FiniteJointLossMildFold23 FiniteJointLossMildFoldExact FiniteGreedyOriginWideGcd FiniteGreedyOriginWideTriangle FiniteGreedyOriginWideTriangleFit FiniteGreedyOriginWideTriangleMeet FiniteGreedyOriginWideTriangleResult FiniteGreedyOriginWideTriangleTwo FiniteGreedyOriginWideTriangleEven FiniteGreedyOriginWideTriangleRange FiniteGreedyOriginWideTriangleLow FiniteGreedyOriginWideTriangleClash FiniteGreedyOriginWideBridge FiniteGreedyOriginWideBridgeRun FiniteGreedyOriginWideBridgeFit FiniteGreedyOriginWideBridgeTop FiniteGreedyOriginWideBridgeSlot FiniteGreedyOriginWideBridgeThree FiniteGreedyOriginWideBridgeProduct FiniteGreedyOriginWideBridgeStrong FiniteGreedyOriginWideBridgeThird FiniteGreedyOriginWideBridgeDescent FiniteOrbitCenterLcm FiniteOrbitCenterBlocked FiniteOrbitThreeGcd FiniteOrbitThreePeak FiniteOrbitThreeCross FiniteOrbitThreeFit FiniteOrbitThreeCharge FiniteOrbitThreeHigh FiniteOrbitThreeRetain FiniteOrbitThreeMedian FiniteOrbitThreeRange FiniteOrbitThreeRangeHigh FiniteOrbitRangeRetain FiniteOrbitRangeBridge FiniteOrbitRangeArithmetic FiniteOrbitRangeStrong FiniteOrbitRangePay FiniteOrbitRangeTop FiniteOrbitRangeMeet FiniteOrbitRangeDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Uniform growth on both sides of a deletion

Put X = a(z), w = z−1, Y = a(w). At any Peak, if i > 0,
64i² ≤ p, 32i² ≤ q and 8i ≤ w, then for z = rx with 1 < r ≤ p/3,

    X^i a(qz) ≤ Y^i a(pqx),    X^i ≤ Y^i F_p(r).

Cover pz and qz by multiples of (c+1)w with enough space to
compare Q_c(kw) at **any** odd 1 ≤ k ≤ 2q. This gives
X a(ckw) < Y a((c+1)kw) when the upper index is below pqz,
16(c+1)² ≤ p, 8(c+1)² ≤ q and 4(c+1) ≤ w. Start at the first
odd k with ikw ≥ qz and go up to 2ikw. Then project the Peak
to Q_q(px) ≤ Q_q(z). See [FiniteOrbitMixedFree](A211384Track22FiniteOrbitMixedFree.lean).

With 144i² ≤ p, 72i² ≤ q and 12i ≤ w, instead take k minimal odd
with 4ikw ≥ qz. The run from 2ikw to 3ikw lies between qz/2
and 5qz/6. This proves X^i a(u) ≤ Y^i a(v) whenever
2u ≤ qz and 6v ≥ 5qz. See [FiniteOrbitMixedMiddle](A211384Track22FiniteOrbitMixedMiddle.lean).

In particular for a passing one-sided Peak, z ≥ 27 and Y < 2(J+1),
take i ≥ 2 with these latter bounds. For every proper divisor x of z,

    Y^(i−2) gcd(a(qx),X) ≤ trimFuel q z x.

This includes x = z/2 with no square root or alignment hypothesis.
For 1 < r ≤ p/3 dividing z we also have Y^i < F_p(r). Violation of
either inequality at composite z gives descent. See
[FiniteOrbitAllUniform](A211384Track22FiniteOrbitAllUniform.lean)
and [FiniteOrbitMixedHigh](A211384Track22FiniteOrbitMixedHigh.lean).

### Many pairs and a binary restriction

Keep the passing, one-sided and high-slot assumptions. For p = q ≥ 4913
and k ≥ 1, take 4k−1 pairwise coprime divisors of z in (p/4,p/3].
For any b with 4 lcm(1,...,b)^(3(⌊log₂(p²z)⌋+1)) ≤ Y there are k
disjoint pairs of earlier incomparable indices dividing p²z. In each
pair the multipliers share a prime power above b. The prime powers
can vary with the pair. See [FiniteGreedyOriginWideLoadDescent](A211384Track22FiniteGreedyOriginWideLoadDescent.lean).

For p = 2 and odd z divisible by 5 with at most six distinct primes,
q < 40756. If Y Q₂(z) < 6 Q₂(z−1), q belongs to
{13,17,19,23,29,31,41,43,47,67,73}. See
[FiniteJointLossMildBridgeEleven](A211384Track22FiniteJointLossMildBridgeEleven.lean).
The general descent remains open.

After FiniteOrbitRangeDescent and the core modules, run

```sh
for suffix in FiniteJointLossMildGapDescent FiniteJointLossMildFoldCycle FiniteJointLossMildBridge FiniteJointLossMildBridgePair FiniteJointLossMildBridgeShift FiniteJointLossMildBridgeSeven FiniteJointLossMildBridgeFive FiniteJointLossMildBridgeDouble FiniteJointLossMildBridgeSeventy FiniteJointLossMildBridgeEleven FiniteGreedyOriginWideRows FiniteGreedyOriginWideRowsApart FiniteGreedyOriginWideRowsBound FiniteGreedyOriginWideRowsThree FiniteGreedyOriginWideRowsFrame FiniteGreedyOriginWideRowsForce FiniteGreedyOriginWideRowsSurvive FiniteGreedyOriginWideRowsMore FiniteGreedyOriginWideRowsPack FiniteGreedyOriginWideRowsMeet FiniteGreedyOriginWideRowsPort FiniteGreedyOriginWideRowsCoprime FiniteGreedyOriginWideRowsRange FiniteGreedyOriginWideRowsDescent FiniteGreedyOriginWideLoad FiniteGreedyOriginWideLoadScale FiniteGreedyOriginWideLoadCost FiniteGreedyOriginWideLoadPiece FiniteGreedyOriginWideLoadColumn FiniteGreedyOriginWideLoadTotal FiniteGreedyOriginWideLoadBound FiniteGreedyOriginWideLoadForce FiniteGreedyOriginWideLoadImage FiniteGreedyOriginWideLoadLinear FiniteGreedyOriginWideLoadDescent FiniteOrbitMixedRetain FiniteOrbitMixedBridge FiniteOrbitMixedFit FiniteOrbitMixedRun FiniteOrbitMixedUpper FiniteOrbitMixedFree FiniteOrbitMixedHigh FiniteOrbitMixedMiddle FiniteOrbitMixedRest FiniteOrbitAllUniform
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Removing a family of exceptional factors

Assume a passing one-sided Peak with z ≥ 27, Y = a(z−1) < 2(J+1),
144i² ≤ p, 72i² ≤ q and 12i ≤ z−1. Let S be a set of prime
divisors of z. Put k = max(0,|S|−1) and suppose k+2 ≤ i.
Take positive odd coefficients f(r) with

    q(z/r) ≤ f(r)(z−1),    3 ∏ f(r) ≤ q.

Then every t > 0 with Q_q(z) dividing t ∏ F_q(r) satisfies

    Y^(i−k−2) ∏ gcd(a(q(z/r)),a(z)) ≤ t.

In particular this holds for the product of multiplier(qj) over
proper divisors j of z with a(qj) not dividing a(z) ∏ F_q(r).
Combine the covered terms below qz/2 and use the interval estimate
from there to qz. See [FiniteOrbitTrimHigh](A211384Track22FiniteOrbitTrimHigh.lean).
For |S| = 1 the coefficient hypothesis can be omitted.

Write δ(A,t) = A/gcd(A,t). If i ≥ 2 and δ(Q_q(z),t) has at most d
distinct prime factors, with t Y^max(0,d−1) < Y^(i−2), then some
set S of at most d prime divisors of z other than q satisfies

    at least two members are below q,    q < 3 ∏ (2⌊q/r⌋+1).

If there is just one small member, apply the singleton bound there
and charge at most Y for every other factor. In particular for d = 2
there are primes r < s < q dividing z with rs < 27q. See
[FiniteOrbitTrimPattern](A211384Track22FiniteOrbitTrimPattern.lean)
and [FiniteOrbitTrimPairDescent](A211384Track22FiniteOrbitTrimPairDescent.lean).

### A single power shared by many incomparable earlier multipliers

Keep the passing, one-sided and high-slot hypotheses with p = q.
Let n = p²z and take at least 4k distinct divisors r of z with
1 < r ≤ p/3, such that every three have lcm above p². For k > 0
and 16k² ≤ i with 24i² ≤ p let B be the lcm of the gcds of the
multipliers over every family of more than k pairwise incomparable
positive proper divisors of n. Then

    Y^(i−16k²) < B^(⌊log₂ n⌋+1).

For i = 16k²+1 and lcm(1,...,b)^(⌊log₂ n⌋+1) ≤ Y, some single
prime power above b therefore occurs on more than k incomparable
proper divisors. See [FiniteGreedyOriginWideManyShare](A211384Track22FiniteGreedyOriginWideManyShare.lean)
and [FiniteGreedyOriginWideManyDescent](A211384Track22FiniteGreedyOriginWideManyDescent.lean).

For p = 2, odd z divisible by 5 with at most six distinct primes
and Y Q₂(z) < 6 Q₂(z−1), the list of q is reduced to
{13,19,23,41,43,47} in [FiniteJointLossMildCapSix](A211384Track22FiniteJointLossMildCapSix.lean).
These conditions still leave cases open.

After FiniteOrbitAllUniform and the core modules, run

```sh
for suffix in FiniteJointLossMildCap FiniteJointLossMildCapRight FiniteJointLossMildCapThird FiniteJointLossMildCapRise FiniteJointLossMildCapPair FiniteJointLossMildCapEight FiniteJointLossMildCapCross FiniteJointLossMildCapCrossPair FiniteJointLossMildCapSixty FiniteJointLossMildCapSeventy FiniteJointLossMildCapSix FiniteGreedyOriginWideMany FiniteGreedyOriginWideManyCost FiniteGreedyOriginWideManyAt FiniteGreedyOriginWideManyForce FiniteGreedyOriginWideManyMinimal FiniteGreedyOriginWideManyCount FiniteGreedyOriginWideManyPack FiniteGreedyOriginWideManyThin FiniteGreedyOriginWideManyBuild FiniteGreedyOriginWideManyLayers FiniteGreedyOriginWideManySources FiniteGreedyOriginWideManyDescent FiniteGreedyOriginWideManyCeiling FiniteGreedyOriginWideManyTotal FiniteGreedyOriginWideManyCommon FiniteGreedyOriginWideManyExact FiniteGreedyOriginWideManyShare FiniteOrbitTrimTwo FiniteOrbitTrimRun FiniteOrbitTrimCover FiniteOrbitTrimHigh FiniteOrbitTrimOdd FiniteOrbitTrimOne FiniteOrbitTrimCancel FiniteOrbitTrimSparse FiniteOrbitTrimPattern FiniteOrbitTrimPairLimit FiniteOrbitTrimPairDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two prime powers in the parts that do not overlap

At any Peak put X = a(z), Y = a(z−1). Take i > 0,
576i² ≤ p, 300i² ≤ q, 24i ≤ z−1. Then

    X^i a(u) ≤ Y^i a(qz)    whenever 5u ≤ 4qz.

Cover the last fifth using an odd multiple of z−1 and repeat
the base jump i times. See [FiniteOrbitFinalRun](A211384Track22FiniteOrbitFinalRun.lean).

Now assume a passing one-sided test at Y+2, z ≥ 27 and Y < 2(J+1).
Suppose t > 0, tY < Y^(i−2) and D = δ(Q_q(z),t) has at most two
distinct prime factors. Then there are primes r < s < q dividing z
with rs < 2q. Put U = F_q(r) and V = F_q(s). We have

    D divides lcm(U,V),
    δ(D,V) divides δ(U,V),    δ(D,U) divides δ(V,U).

The two quantities on the left of the second line are powers of
distinct primes, each power greater than Y. In fact
t δ(D,V) ≥ Y^(i−2) gcd(a(q(z/r′)),X) for r′ = s and likewise
for δ(D,U) with r′ = r. For rs ≥ 2q round q/r and q/s up strictly,
taking the first coefficient odd. The product is at most 4q/5,
so both terms fit below the last growth interval. See
[FiniteOrbitFinalCover](A211384Track22FiniteOrbitFinalCover.lean),
[FiniteOrbitFinalNeeded](A211384Track22FiniteOrbitFinalNeeded.lean)
and [FiniteOrbitFinalDouble](A211384Track22FiniteOrbitFinalDouble.lean).

### Repetitions outside the first prime layer

Keep the passing one-sided and high-slot conditions with p = q.
For positive d let H(d) = (∏ multiplier(j) over j dividing d) / a(d).
Put E = H(p²z)/H(pz). Take k ≥ 4 pairwise coprime divisors r of z
with 3r ≤ p and p² < r³. If k²+1 ≤ i and 24i² ≤ p then

    X⁴ a(pz)^(k−4) Y^((2(i−k²)−1)k) < E⁴.

See [FiniteGreedyOriginWideOuterDescent](A211384Track22FiniteGreedyOriginWideOuterDescent.lean).
In the earlier antichain bound the product of the lcms for successive
widths divides H(p²z). Restricting the indices to those outside pz
gives a product dividing E. See [FiniteGreedyOriginWideDebtColumn](A211384Track22FiniteGreedyOriginWideDebtColumn.lean).

### Binary restrictions

At the odd binary Peak in the preceding section, if 25 divides z,
only q = 13 remains under the binary drop. See
[FiniteJointLossMildBumpThirteen](A211384Track22FiniteJointLossMildBumpThirteen.lean).
Separately, at any passing one-sided Peak with p = 2, z ≥ 26,
Q₂(z−1) ≤ Q₂(z), z^161 ≤ q^41 and StrictBefore(2qz),

    16 Ω(z−1) gcd(Q₂(q),Q_z(q−1)) Y² < Q₂(z) X².

This removes the earlier fourfold jump hypothesis in this test.
See [FiniteReturnTraceResult](A211384Track22FiniteReturnTraceResult.lean).
The general descent remains open.

After FiniteOrbitTrimPairDescent and the core modules, run

```sh
for suffix in FiniteJointLossMildBump FiniteJointLossMildBumpRight FiniteJointLossMildBumpThird FiniteJointLossMildBumpRise FiniteJointLossMildBumpNineteen FiniteJointLossMildBumpPay FiniteJointLossMildBumpForty FiniteJointLossMildBumpFinal FiniteJointLossMildBumpThirteen FiniteReturnTrace FiniteReturnTraceEdge FiniteReturnTraceSum FiniteReturnTraceChain FiniteReturnTraceLower FiniteReturnTraceMiddle FiniteReturnTraceBound FiniteReturnTraceResult FiniteGreedyOriginWideDebt FiniteGreedyOriginWideDebtRest FiniteGreedyOriginWideDebtSum FiniteGreedyOriginWideDebtProduct FiniteGreedyOriginWideDebtRange FiniteGreedyOriginWideDebtOuter FiniteGreedyOriginWideDebtOutside FiniteGreedyOriginWideDebtShare FiniteGreedyOriginWideDebtBudget FiniteGreedyOriginWideDebtSelect FiniteGreedyOriginWideDebtAvoid FiniteGreedyOriginWideDebtAbundant FiniteGreedyOriginWideDebtSmall FiniteGreedyOriginWideDebtImage FiniteGreedyOriginWideDebtUpper FiniteGreedyOriginWideDebtColumn FiniteGreedyOriginWideOuter FiniteGreedyOriginWideOuterPressure FiniteGreedyOriginWideOuterFill FiniteGreedyOriginWideOuterMain FiniteGreedyOriginWideOuterProduct FiniteGreedyOriginWideOuterDescent FiniteOrbitFinalRun FiniteOrbitFinalRound FiniteOrbitFinalCover FiniteOrbitFinalSparse FiniteOrbitFinalSupport FiniteOrbitFinalLcm FiniteOrbitFinalPrimary FiniteOrbitFinalNeeded FiniteOrbitFinalDouble
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Large multipliers on different branches

Let X = a(z), Y = a(z−1), D = δ(Q_q(z),t), with t positive.
Assume a passing one-sided test at Y+2, z ≥ 27 and Y < 2(J+1).
For i ≥ 2 with 144i² ≤ p, 72i² ≤ q and 12i ≤ z−1,
if z = drx, r > 1 and 24id ≤ q then

    X^i a(qx) ≤ Y^i a(qrx),
    Y^(i−2) < δ(F_q(d),F_q(dr)).

See [FiniteOrbitSourceEdge](A211384Track22FiniteOrbitSourceEdge.lean).
Suppose t lcm(1,…,b)^(⌊log₂ z⌋+2) ≤ Y^(i−2). For every divisor
d of z with 12id ≤ q, ω(d) ≥ 2 and ω(d) > k ω(D), some prime
power u^j > b with u dividing D occurs in more than k multipliers
at qv. The v are pairwise incomparable proper divisors of z
outside the divisors of z/d. Each power survives cancellation
of both X and a(q(z/d)). See
[FiniteOrbitSourceMass](A211384Track22FiniteOrbitSourceMass.lean).

In the preceding two-prime case, with its own size hypotheses,
each of the two prime bases occurs in an earlier multiplier
at qv through a power whose (⌊log₂ z⌋+2)-th power exceeds Y.
The two indices are incomparable. See
[FiniteOrbitSourceDouble](A211384Track22FiniteOrbitSourceDouble.lean).

For p = q the previous bound on E⁴ also follows if the product
of distinct primes r dividing z with (3r)³ ≤ p or
p² < r³ and 3r ≤ p reaches ⌊p/3⌋^k, keeping k ≥ 4,
k²+1 ≤ i and 24i² ≤ p. See
[FiniteGreedyOriginWidePacketProduct](A211384Track22FiniteGreedyOriginWidePacketProduct.lean).
These conditions restrict a passing test and leave the full descent open.

After FiniteOrbitFinalDouble and the core modules, run

```sh
for suffix in FiniteGreedyOriginWidePacket FiniteGreedyOriginWidePacketGap FiniteGreedyOriginWidePacketInduction FiniteGreedyOriginWidePacketProduct FiniteOrbitSourceExclusive FiniteOrbitSourceWindow FiniteOrbitSourceCost FiniteOrbitSourceEdge FiniteOrbitSourcePiece FiniteOrbitSourceWidth FiniteOrbitSourceMany FiniteOrbitSourcePower FiniteOrbitSourceCount FiniteOrbitSourcePack FiniteOrbitSourceMass FiniteOrbitSourceDouble
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Reconstructing divisors from earlier greedy multipliers

At a passing one-sided Peak with z ≥ 27 and Y < 2(J+1), put
D = δ(Q_q(z),t) for positive t, H = lcm(1,…,b)^(⌊log₂ z⌋+2).
For each prime u dividing D let k be minimal with u^k > b.
Let T(u) consist of v dividing z with u^k dividing both
multiplier(qv) and δ(a(qv),a(z)). All these v are proper divisors.

Suppose 2 ≤ i, 144i² ≤ p, 72i² ≤ q, 12i ≤ z−1 and tH ≤ Y^(i−2).
For every y dividing z with 24i(z/y) ≤ q, take for each u a divisor
v of y in T(u) ∪ {1} maximizing the valuation of a(qv) at u.
Their lcm equals y. If it were a proper divisor, the jump to y
would force a larger valuation at some eligible site. Therefore

    #{y dividing z with 24i(z/y) ≤ q} ≤ ∏_{u dividing D prime} (1+|T(u)|).

The left side is at least τ(d) for any d dividing z with 24id ≤ q.
See [FiniteOrbitCodeRecover](A211384Track22FiniteOrbitCodeRecover.lean)
and [FiniteOrbitCodeDivisors](A211384Track22FiniteOrbitCodeDivisors.lean).

Now take 576i² ≤ p, 300i² ≤ q, 24i ≤ z−1, tHY < Y^(i−2) and ω(D) ≤ 2.
Then D has exactly two prime factors u,v. There are coprime divisors
r,s of z with 1 < r < s < q and rs < 2q such that

    z/r ∈ T(u),    z/s ∈ T(v),    Q_q(z) divides tH lcm(F_q(r),F_q(s)).

These r,s may be composite. Both greedy multipliers at the actual
source indices exceed b. Trace the full valuation down to one
multiplier per prime, losing at most H in total. A single proper
divisor cannot pay for both, so their lcm is z. Rounding on the two
complementary divisors bounds their product as before.
See [FiniteOrbitCodeActual](A211384Track22FiniteOrbitCodeActual.lean)
and [FiniteOrbitCodeEscape](A211384Track22FiniteOrbitCodeEscape.lean).

### Further consequences for equal primes and binary comparisons

Keep the one-sided, passing and high-slot assumptions with p = q.
Put P = ∏ r over distinct prime divisors r of z with 3r ≤ p.
If P ≥ ⌊p/3⌋^k, k ≥ 12, C = binom(k−1,4) < i and 24i² ≤ p,
then X^12 a(pz)^(k−12) Y^((3(i−C)−1)k) < E^12 with E as above.
See [FiniteGreedyOriginWideBundleProduct](A211384Track22FiniteGreedyOriginWideBundleProduct.lean).

For p ≥ 3375 and 24i² ≤ p write s = ω(Q_p(pz)).
If P ≥ ⌊p/3⌋^k, k ≥ 5, 4ms < k and (1+j(⌊log₂ p²⌋+1))s ≤ i
with i positive, a power above Y^j of one prime dividing Q_p(pz)
divides the multipliers at more than m incomparable proper divisors
of p²z, all at least z and outside the divisors of pz.
See [FiniteGreedyOriginWideTallSparse](A211384Track22FiniteGreedyOriginWideTallSparse.lean).

At a passing one-sided binary Peak with z ≥ 26 and Q₂(z−1) ≤ Q₂(z),
Q₂ is nondecreasing on [q(z−1),qz). When 2i+1 is prime and i,i+1
belong to this interval, Q₂(i+1) is the least multiple of K₂(i+1)
at least Q₂(i). See [FiniteReturnSlopeOrder](A211384Track22FiniteReturnSlopeOrder.lean)
and [FiniteReturnSlopeCheck](A211384Track22FiniteReturnSlopeCheck.lean).
Separately assume a passing one-sided binary Peak, z odd with six
distinct prime factors including 5, z ≥ 27, Y < 2(J+1), Q₂(z)Y < 6Q₂(z−1)
and q ≥ 41. Then the step at qz/5 at most doubles.
See [FiniteJointLossMildResetLow](A211384Track22FiniteJointLossMildResetLow.lean).
The general descent remains open.

After FiniteOrbitSourceDouble and the core modules, run

```sh
for suffix in FiniteGreedyOriginWideBundle FiniteGreedyOriginWideBundleInduction FiniteGreedyOriginWideBundlePrime FiniteGreedyOriginWideBundleScale FiniteGreedyOriginWideBundleSmall FiniteGreedyOriginWideBundleFive FiniteGreedyOriginWideBundleCost FiniteGreedyOriginWideBundleSheet FiniteGreedyOriginWideBundlePressure FiniteGreedyOriginWideBundleTotal FiniteGreedyOriginWideBundleProduct FiniteGreedyOriginWideTall FiniteGreedyOriginWideTallSheet FiniteGreedyOriginWideTallCount FiniteGreedyOriginWideTallShare FiniteGreedyOriginWideTallSelect FiniteGreedyOriginWideTallAt FiniteGreedyOriginWideTallSixth FiniteGreedyOriginWideTallTrace FiniteGreedyOriginWideTallResult FiniteGreedyOriginWideTallResidual FiniteGreedyOriginWideTallLarge FiniteGreedyOriginWideTallThreshold FiniteGreedyOriginWideTallFamily FiniteGreedyOriginWideTallSparse FiniteJointLossMildReset FiniteJointLossMildResetFee FiniteJointLossMildResetBalance FiniteJointLossMildResetChain FiniteJointLossMildResetPaid FiniteJointLossMildResetUpper FiniteJointLossMildResetLine FiniteJointLossMildResetBound FiniteJointLossMildResetLow FiniteReturnSlope FiniteReturnSlopeOrder FiniteReturnSlopeCost FiniteReturnSlopePath FiniteReturnSlopeStrong FiniteReturnSlopeCount FiniteReturnSlopeBoth FiniteReturnSlopeJoint FiniteReturnSlopeRise FiniteReturnSlopeNext FiniteReturnSlopeExact FiniteReturnSlopeFloor FiniteReturnSlopeBalance FiniteReturnSlopeSum FiniteReturnSlopePrime FiniteReturnSlopeOdd FiniteReturnSlopeCheck FiniteOrbitCodeSeparate FiniteOrbitCodeRecover FiniteOrbitCodeCapacity FiniteOrbitCodeDivisors FiniteOrbitCodeTrace FiniteOrbitCodeCredit FiniteOrbitCodeProper FiniteOrbitCodeFit FiniteOrbitCodeFull FiniteOrbitCodeOrder FiniteOrbitCodeOrient FiniteOrbitCodeActual FiniteOrbitCodeEscape
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Localizing the pair at each earlier divisor

Keep the two-prime hypotheses above, with i positive. Write z = dy,
y > 1 and 300id ≤ q. Then either multiplier(qy) > b or there are
coprime divisors r,s of y such that

    1 < r < s ≤ ⌊qy/(z−1)⌋,    rs ≤ 2⌊qy/(z−1)⌋,
    multiplier(q(y/r)) > b,    multiplier(q(y/s)) > b.

Place the last growth interval below qy. For any 5u ≤ 4qy we have
X^i a(u) ≤ Y^i a(qy). Trace the valuation at each of the two primes
using only divisors of y. If neither reaches its threshold at y
itself, their sources must span y. Round up using ⌊qy/(z−1)⌋ in
place of q to bound the product of the two deletion sizes. See
[FiniteOrbitForkForce](A211384Track22FiniteOrbitForkForce.lean).

Take a set S of such d with ⌊qz/(z−1)⌋(j−d) < dj whenever d < j
in S. Let M count those d with multiplier(q(z/d)) ≤ b. Then
at least |S|+M divisors v of z have qv ≥ z−1 and multiplier(qv) > b.
Indeed no such v can divide both z/d and z/j. The same count holds
if lcm(d,j)(z−1) > qz replaces the spacing condition.
See [FiniteOrbitForkDescent](A211384Track22FiniteOrbitForkDescent.lean).

### Repeated primes and binary jumps

For p = q < z with the passing, one-sided and high-slot assumptions,
set n = p²z and x = n/d where d divides z and p ≤ d.
Take a set K of pairwise coprime integers r with 1 < r < d,
3d ≤ pr and product dividing d. Put k = |K| and s = ω(δ(Q_d(x),b)).
Take b,w,i positive with 24i² ≤ p. If

    (Y w^(⌊log₂(p²)⌋+1))^s b ≤ Y^i,    (m+1)^s < 2^k−1,

one power of a prime dividing δ(Q_d(x),b) exceeds w and divides
the multipliers at more than j incomparable proper divisors of n
at least z and outside the divisors of x whenever j(k−1) ≤ m.
For s = 1 and k ≥ 2 the power can be chosen to occur on at least
2^k−2 distinct indices with antichains of sizes binom(k,j) for
all 0 < j < k. See
[FiniteGreedyOriginWidePayPatternResult](A211384Track22FiniteGreedyOriginWidePayPatternResult.lean)
and [FiniteGreedyOriginWidePayCubeResult](A211384Track22FiniteGreedyOriginWidePayCubeResult.lean).

In the preceding odd binary case with 5 dividing z, at most six
distinct primes and q ≥ 41, put m = qz/5. Some d between m−3 and
m−1 exceeds 5⌊m/5⌋ and satisfies 27a(d−1) < a(d) = M(d) and
a(m) ≤ 1458a(d). All prime factors of d above 3 are at least 23.
There are at least three such primes if 6 does not divide d.
See [FiniteJointLossMildMarginDescent](A211384Track22FiniteJointLossMildMarginDescent.lean).
For the different binary case Q₂(z−1) ≤ Q₂(z), z even and
3 dividing z, either an earlier parity loss occurs or z has a
prime factor at least 181. This assumes a passing one-sided test
and z ≥ 27. See [FiniteReturnSilentEarly](A211384Track22FiniteReturnSilentEarly.lean).
None of these arguments eliminates the unrestricted case.

After FiniteOrbitCodeEscape and the core modules, run

```sh
for suffix in FiniteGreedyOriginWidePay FiniteGreedyOriginWidePayPair FiniteGreedyOriginWidePayDepth FiniteGreedyOriginWidePayFace FiniteGreedyOriginWidePayLayers FiniteGreedyOriginWidePaySupport FiniteGreedyOriginWidePaySites FiniteGreedyOriginWidePaySeparate FiniteGreedyOriginWidePayCount FiniteGreedyOriginWidePayProduct FiniteGreedyOriginWidePayResult FiniteGreedyOriginWidePayCube FiniteGreedyOriginWidePayCubeBuild FiniteGreedyOriginWidePayCubeCost FiniteGreedyOriginWidePayCubeDepth FiniteGreedyOriginWidePayCubeResult FiniteGreedyOriginWidePayPatterns FiniteGreedyOriginWidePayRecover FiniteGreedyOriginWidePayCapacity FiniteGreedyOriginWidePayPatternMap FiniteGreedyOriginWidePayPatternDebt FiniteGreedyOriginWidePayPatternLevel FiniteGreedyOriginWidePayPatternPower FiniteGreedyOriginWidePayPatternResult FiniteJointLossMildJump FiniteJointLossMildJumpRow FiniteJointLossMildJumpForty FiniteJointLossMildJumpFinal FiniteJointLossMildJumpShort FiniteJointLossMildJumpCoarse FiniteJointLossMildJumpHigh FiniteJointLossMildJumpLarge FiniteJointLossMildMargin FiniteJointLossMildMarginPaid FiniteJointLossMildMarginCube FiniteJointLossMildMarginLow FiniteJointLossMildMarginCharge FiniteJointLossMildMarginBoth FiniteJointLossMildMarginGap FiniteJointLossMildMarginProduct FiniteJointLossMildMarginSkip FiniteJointLossMildMarginSix FiniteJointLossMildMarginResidue FiniteJointLossMildMarginDescent FiniteReturnSilent FiniteReturnSilentCert FiniteReturnSilentPrimes FiniteReturnSilentBound FiniteReturnSilentRightCert FiniteReturnSilentRight FiniteReturnSilentTwo FiniteReturnSilentResult FiniteReturnSilentEarly FiniteReturnSilentWitness FiniteReturnSilentChain FiniteReturnSilentOdd FiniteReturnSilentEnd FiniteReturnSilentDouble FiniteReturnSilentExtra FiniteReturnSilentDrop FiniteReturnSilentRightTrace FiniteOrbitForkRun FiniteOrbitForkExclude FiniteOrbitForkRound FiniteOrbitForkCompare FiniteOrbitForkSpan FiniteOrbitForkOrder FiniteOrbitForkSites FiniteOrbitForkForce FiniteOrbitForkPool FiniteOrbitForkDistance FiniteOrbitForkTotal FiniteOrbitForkDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Earlier sources without any bound on the number of primes in the quotient

Assume a passing one-sided Peak with z ≥ 27 and Y < 2(J+1).
Let S be a set of divisors d of z with 1 < z/d < 2^n and
24id ≤ q. Suppose the lcm of each two distinct members exceeds q,
i ≥ 2, 144i² ≤ p, 72i² ≤ q, 12i ≤ z−1, b > 0 and

    Y^(|S|−1) lcm(1,…,b)^n ≤ Y^(i−2).

Count M members d with multiplier(q(z/d)) ≤ b. There is an
antichain T of at least |S|+M proper divisors v of z with
multiplier(qv) > b and a(qv) not dividing X. For every d in S,
the lcm of the v in T dividing z/d equals z/d. In the construction
each v is used for just one d. Charge a(q(z/lcm(d,j))) ≤ Y for
every j different from d. After removing these terms the large
multipliers still reconstruct z/d. Retain only maximal indices.
If z/d is a prime power the site z/d itself is forced.
See [FiniteOrbitPrivateMany](A211384Track22FiniteOrbitPrivateMany.lean)
and [FiniteOrbitPrivatePower](A211384Track22FiniteOrbitPrivatePower.lean).

For the following local test write z = dy, y > 1. Take i positive
with 576i² ≤ p, 300i² ≤ q, 24i ≤ z−1 and 300id ≤ q.
Let R consist of primes r dividing y with q(y/r) > z and let

    B = ∏ δ(a(q(y/r)),X) over primes r dividing y outside R.

If multiplier(qy) B Y < Y^(i−2), then |R| ≥ 2. If R = {r,s}
with r < s, we also have s ≤ ⌊qy/(z−1)⌋ and rs ≤ 2⌊qy/(z−1)⌋.
A jump above twice the preceding term at qy gives multiplier(qy) = 1.
This version charges the actual multiplier, and has no assumption
on the number of prime factors of Q_q(z) or y. See
[FiniteOrbitPrivateEarlier](A211384Track22FiniteOrbitPrivateEarlier.lean).
For multiplier(qy) ≤ b, y < 2^n and t lcm(1,…,b)^n Y < Y^(i−2)
with t positive, the absence of the earlier pair in OrbitForkPair
forces at least three incomparable sites that remain after removing
tX. See [FiniteOrbitPrivateTriple](A211384Track22FiniteOrbitPrivateTriple.lean).

### Small primes

Under the same passing and high-slot conditions, at p = q = 3
with eight distinct prime factors of z all at least five, the least
prime is 11 or 13 and the fourth is at most 23.
See [FiniteGreedyOriginOctLimits](A211384Track22FiniteGreedyOriginOctLimits.lean).
In the binary comparison Q₂(z−1) ≤ Q₂(z), for composite even z ≥ 27
satisfying ReturnEvenShape with all primes below 181, a passing
one-sided test forces parity losses at strict earlier quotient
increases inside 2z and qz. See
[FiniteReturnSilentBoth](A211384Track22FiniteReturnSilentBoth.lean).
The full descent remains open.

After FiniteOrbitForkDescent and the core modules, run

```sh
for suffix in FiniteReturnSilentRightLoss FiniteReturnSilentBoth FiniteGreedyOriginOct FiniteGreedyOriginOctFit FiniteGreedyOriginOctLift FiniteGreedyOriginOctOrder FiniteGreedyOriginOctAdvance FiniteGreedyOriginOctCombine FiniteGreedyOriginOctCount FiniteGreedyOriginOctLimits FiniteOrbitPrivateCover FiniteOrbitPrivateRate FiniteOrbitPrivateOnly FiniteOrbitPrivateFamily FiniteOrbitPrivateMax FiniteOrbitPrivateTop FiniteOrbitPrivateMany FiniteOrbitPrivatePower FiniteOrbitPrivatePay FiniteOrbitPrivateDouble FiniteOrbitPrivateTriple FiniteOrbitPrivatePrimes FiniteOrbitPrivateRest FiniteOrbitPrivateMinimum FiniteOrbitPrivateShape FiniteOrbitPrivateDirect FiniteOrbitPrivateNecessary FiniteOrbitPrivateLocal FiniteOrbitPrivateEarlier
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Prime divisors in a restricted interval

Retain the local test above, with i ≥ 5. If a(qy) exceeds twice
the preceding term, either R satisfies the preceding condition
on its size and pair product, or at least i−3 distinct primes r
dividing y satisfy dr > q and every two of them have ratio less
than q. In the second case y ≥ (⌊q/d⌋+1)^(i−3). See
[FiniteOrbitShadeBound](A211384Track22FiniteOrbitShadeBound.lean).

Suppose y is composite, multiplier(qy) = 1 and R fails its condition.
For k ≥ 2 let N count primes r dividing y with q < dr ≤ q^k. Then

    N < i−3  implies  y ≥ (⌊q/d⌋+1)^N (⌊q^k/d⌋+1)^((i−3−N)k).

For dr > q^k repeat Q_q(y/r) along k factors of q. Group
the intervals from y/r up to q^k(y/r) into disjoint chains.
A bound on the maximum overlap bounds B^k, so a large B
forces many distinct primes beyond the cutoff. See
[FiniteOrbitShadeTotal](A211384Track22FiniteOrbitShadeTotal.lean)
and [FiniteOrbitShadeFinal](A211384Track22FiniteOrbitShadeFinal.lean).
At d = 1 the reset is automatic. Consequently z < (q^k+1)^k
forces at least i−3 prime factors of z in (q,q^k] if R fails
its condition. The contrary gives descent. See
[FiniteOrbitShadeCutoffDescent](A211384Track22FiniteOrbitShadeCutoffDescent.lean).

### Ternary and binary tests

At p = q = 3, a passing one-sided Peak with z ≥ 27 coprime
to six and Y < 2(J+1) requires at least **nine** distinct primes
in z. The final eight-prime configuration starts with
13,17,19,23,29,31,37. Use both pairs (23,37) and (29,31)
and compare the products at multipliers 23 and 2. See
[FiniteGreedyOriginOctResult](A211384Track22FiniteGreedyOriginOctResult.lean).

At p = 2 under the same passing and slot hypotheses, take odd z
with 5 dividing z, at most six distinct primes, q ≥ 41 and
Y Q₂(z) < 6 Q₂(z−1). An index d among the three just before
q(z/5) must satisfy a(d) > 27a(d−1), have at least three distinct
prime factors (four if q ≤ 43) and satisfy four simultaneous
Jacobi symbol conditions. See
[FiniteJointLossMildSignDescent](A211384Track22FiniteJointLossMildSignDescent.lean).

In the other comparison Q₂(z−1) ≤ Q₂(z), with z^161 ≤ q^41,
a backward bound on Q₂(q(z−1)) uses both the odd and even moduli
and terms below qz. See
[FiniteReturnOddBound](A211384Track22FiniteReturnOddBound.lean).
The full descent remains open.

After FiniteOrbitPrivateEarlier and the core modules, run

```sh
for suffix in FiniteJointLossMildMarginMinimum FiniteJointLossMildMarginEmpty FiniteJointLossMildMarginOdd FiniteJointLossMildSign FiniteJointLossMildSignCommon FiniteJointLossMildSignOpposite FiniteJointLossMildSignForty FiniteJointLossMildSignReject FiniteJointLossMildSignUnique FiniteJointLossMildSignCount FiniteJointLossMildSignDescent FiniteReturnPitch FiniteReturnPitchCost FiniteReturnPitchPrefix FiniteReturnPitchBand FiniteReturnOddCap FiniteReturnOddPath FiniteReturnOddBound FiniteGreedyOriginOctAny FiniteGreedyOriginOctEleven FiniteGreedyOriginOctSwap FiniteGreedyOriginOctThirteen FiniteGreedyOriginOctLast FiniteGreedyOriginOctFinish FiniteGreedyOriginOctResult FiniteOrbitShadeBase FiniteOrbitShadePack FiniteOrbitShadeUnder FiniteOrbitShadeShape FiniteOrbitShadeChoice FiniteOrbitShadeBound FiniteOrbitShadeSplit FiniteOrbitShadeTotal FiniteOrbitShadeGroup FiniteOrbitShadeJoint FiniteOrbitShadeFinal FiniteOrbitShadeCutoff FiniteOrbitShadeCutoffDescent
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Reversing the greedy recurrence to test an exceptional factor

For a strict upper bound b on a(n), replace b by the largest multiple
of M(n) at most b−1, interpreted as zero if b = 0. The new strict
bound on a(n−1) is equivalent for n ≥ 3. After w replacements the
bound is orbitReverse M w n b. If it stays positive the exact cost
is the sum of 1 plus the remainder at every step. See
[OrbitReverse](A211384Track22OrbitReverse.lean) and
[OrbitReverseCost](A211384Track22OrbitReverseCost.lean).

At a one-sided Peak with composite z ≥ 26, the test passes at Y+2
exactly when both sides pass the following check. For n = pz or qz,
start with ⌈M(n)/2⌉ at n−1, reverse through the step at ⌊n/2⌋+1,
and require a(⌊n/2⌋) to be strictly below the result. Every modulus
needed is computable from this lower half. See
[FiniteOrbitPrefixDescent](A211384Track22FiniteOrbitPrefixDescent.lean).

Suppose the test passes. Fix a prime divisor r of z and i = z/r.
Let L be the lcm of F_p(s) over all other prime divisors s of z.
Put U = F_p(r)/gcd(F_p(r),L). Then

    M(pz) = U L a(z),
    U divides the product of multiplier(pj) over j = z/r^k, k ≥ 1, r^k dividing z.

In fact charge only those j with a(pj) not dividing L a(z).
If any other prime s divides z/j, that term already divides L a(z).
This proves the claim for repeated prime powers as well.
See [FiniteOrbitPrefixSites](A211384Track22FiniteOrbitPrefixSites.lean).

For z ≥ 27 and Y < 2(J+1), at least one side must satisfy
Y a(pz−1) < 7 M(pz), writing p for that side. Given any upper
bound t on U, start the reverse test instead at ⌈7 t L a(z)/Y⌉.
Failure at one deletion on each side gives descent. At p = q just
one deletion suffices. In particular take t = 1 when the whole
chain resets. See [FiniteOrbitPrefixCap](A211384Track22FiniteOrbitPrefixCap.lean)
and [FiniteOrbitPrefixChain](A211384Track22FiniteOrbitPrefixChain.lean).

### Binary descent without enumerating candidate starting quotients

At p = 2 with z ≥ 26 and Q₂(z−1) ≤ Q₂(z), retain the passing
and one-sided hypotheses. Write m = qz. Starting from the known
quotient at ⌊(m−1)/2⌋, the actual odd and even greedy steps
determine Q₂(q(z−1)). This single value must pass ReturnGreedyPath,
using only the prefix strictly below m. See
[FiniteOrbitPrefixQuot](A211384Track22FiniteOrbitPrefixQuot.lean)
and [FiniteReturnGreedyResult](A211384Track22FiniteReturnGreedyResult.lean).

Extend the prefix by a(m) = M(m). The required a(2m) is
t = ⌊Q₂(z)/2⌋ M(m). Reverse t and t+1 from 2m simultaneously.
At m−1 the two values must straddle a(m−1), including the
lower endpoint only. At each earlier stage of this calculation,
the half-open interval must contain a multiple of the next modulus.
After a missed multiple it cannot recover. For composite z a failed
path or interval gives descent, without a size restriction on q.
See [FiniteOrbitPrefixFinal](A211384Track22FiniteOrbitPrefixFinal.lean)
and [FiniteOrbitPrefixSeparate](A211384Track22FiniteOrbitPrefixSeparate.lean).

In the distinct binary case of the preceding Jacobi test, at q = 41
or 43 one of the three offsets must have at least three primes
above 3, all at least 23, and at least four prime factors overall.
This counts distinct primes. Five are needed if 3 divides the offset.
See [FiniteJointLossMildDuoDescent](A211384Track22FiniteJointLossMildDuoDescent.lean).

The reverse tests are exact comparisons. There is no proof that
every candidate fails one of them. The full descent remains open.

After FiniteOrbitShadeCutoffDescent and the core modules, run

```sh
for suffix in FiniteJointLossMildDuo FiniteJointLossMildDuoHigh FiniteJointLossMildDuoSplit FiniteJointLossMildDuoLimit FiniteJointLossMildDuoLow FiniteJointLossMildDuoMid FiniteJointLossMildDuoTop FiniteJointLossMildDuoRange FiniteJointLossMildDuoPaid FiniteJointLossMildDuoStrict FiniteJointLossMildDuoExclude FiniteJointLossMildDuoThree FiniteJointLossMildDuoDescent FiniteReturnGreedyCap FiniteReturnGreedyBand FiniteReturnGreedyPath FiniteReturnGreedyResult FiniteOrbitPrefixMod FiniteOrbitPrefixDescent FiniteOrbitPrefixUnique FiniteOrbitPrefixCost FiniteOrbitPrefixAllows FiniteOrbitPrefixCap FiniteOrbitPrefixCovers FiniteOrbitPrefixSites FiniteOrbitPrefixQuot FiniteOrbitPrefixChain FiniteOrbitPrefixTarget FiniteOrbitPrefixBand FiniteOrbitPrefixFinal FiniteOrbitPrefixSeparate
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A specific earlier multiplier when the cap fails

Assume a passing one-sided Peak with p = q, z ≥ 27 and Y < 2(J+1).
For r prime dividing z exactly once, let i = z/r. If the reverse
comparison with t in place of U fails, then

    t < multiplier(pi),    t a(pi) ≤ (t+1) a(pi−1).

Indeed U must exceed t and divides this one multiplier. Apply the
greedy upper bound on the increment. This locates the earlier slow
step at pi without searching over the chain. It does not by itself
give an earlier unit increment. See
[FiniteOrbitPrefixWitness](A211384Track22FiniteOrbitPrefixWitness.lean).

After FiniteOrbitPrefixSeparate and the core modules, run

```sh
for suffix in FiniteOrbitPrefixWitness
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### The floor test at a prime square and the cost of crossing its threshold

Let p be an odd prime with a unit step at p². Write A = a(p²),
X = a(p), W = A−a(p(p−1)). Either W ≥ X² or W ≤ X.
In the latter case take any prime q > p with
p(p−1) ≤ t(q−1) < tq < p². Write B = a(q−1), C = B+1,
D = ⌊(A−1)/(BC)⌋ and R = a(t)/gcd(a(t),BC). Then

    z = ⌊(A−1)/C⌋ mod B = ⌊(A−1)/B⌋ mod C,
    t ≤ z < X,    a(t) divides z,    R divides D,
    a(tq) = DBC + zC,    a(t(q−1)) = DBC + zB.

Thus either A ≤ (X−1)B+X or RBC + a(t)C < A.
See [OrbitTightFloor](A211384Track22OrbitTightFloor.lean)
and [OrbitTightResidual](A211384Track22OrbitTightResidual.lean).

Suppose (X−1)B+X < A ≤ (X−1)a(r−1)+X, r−1 ≤ 2q.
Set g = r−1−q and take any m ≥ g with (m+1)(X−1) ≤ RB.
Some q < i < r has g M(i) > mC. It has at least two distinct
prime divisors. For every prime s dividing i we have
g M(i)/a(i/s) > m. This quotient removes the full contribution
of the maximal proper divisor i/s from the lcm.
See [FiniteOrbitTightSquare](A211384Track22FiniteOrbitTightSquare.lean).
The test gives no contradiction if large moduli occur at these i.

At A = X², factor t = ij. On any disjoint collection of intervals
[j(q−1),jq] in [x,y], with i fixed, p ≤ x, p(p−1) ≤ ix and iy < p²,
the product of Q_j(q)/Q_j(q−1) is at most Q_i(x)/Q_i(y).
Each factor is at least one. See
[OrbitTightCharge](A211384Track22OrbitTightCharge.lean).
For intervals in the other direction, if p < q and
p(p−1) ≤ tq < u(q−1) < p², even for composite q we have
(a(q−1)−X)a(q) < X² M(q). See
[OrbitTightArbitrary](A211384Track22OrbitTightArbitrary.lean).

After FiniteOrbitPrefixWitness and the core modules, run

```sh
for suffix in FiniteOrbitTightRows FiniteOrbitTightSource FiniteOrbitTightSquare
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A strict square bound before the first quotient decrease

For every x ≥ 3 with a(x²) ≤ a(x)² there are primes p,q, at least
one odd, and a base z > 1 with pqz ≤ x² and Q_p(qz) < Q_p(z).
See [FiniteOrbitMeshSquare](A211384Track22FiniteOrbitMeshSquare.lean).

Here is the proof in the absence of such a decrease. The odd member
v of x−1,x gives

    Q₂(v) a(x) a(x−1) ≤ 3 a(x(x−1)).

For x ≥ 20 and M(x) ≤ a(⌊x/2⌋) the greedy step gives
2a(x) ≤ 3a(x−1), so 10a(x)² ≤ 9a(x(x−1)). This handles
prime powers. For any d > 1 and odd w > 0 the two product
comparisons at d with factors w,w and d,w² imply

    a(d²) a(wd)² ≤ a((wd)²) a(d)².

Choose d to be the full power of two in x if x is even, or any prime
factor if x is odd. When d = 2 use Q₂(x) a(x)² ≤ 3a(x²) instead.
Small inputs are checked by monotonicity between computed endpoints.
See [OrbitMeshSquare](A211384Track22OrbitMeshSquare.lean).

For a prime p ≥ 96 with a(p²) = a(p)², a decrease occurs by p(p−1).
At d dividing p−1 the ratio a(dp)/(a(d)a(p)) is integral and at
p−1 it equals one. If the ratio is at least two at d, there are
a prime r and an x with d dividing x and rx dividing p−1 such
that Q_p(rx) + a(p) ≤ Q_p(x) and 2Q_r(px) ≤ Q_r(x).
See [OrbitMeshEdge](A211384Track22OrbitMeshEdge.lean) and
[OrbitMeshJump](A211384Track22OrbitMeshJump.lean).
A quotient decrease alone does not supply a composite unit step.

After FiniteOrbitTightSquare and the core modules, run

```sh
for suffix in FiniteOrbitMeshSquare
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Products at smaller indices and a lower bound for the exceptional factor

Suppose there is no quotient decrease at pqz < n for primes p,q,
at least one odd, and z > 1. Then

    2 a(x)² < a(x(x−1))                if x ≥ 5 and x(x−1) < n,
    2 a(x) a(y) < a((x−1)(y−1))        if 4 ≤ y ≤ x, x ≥ 7 and (x−1)(y−1) < n,

where the second inequality requires x ≥ 11 when y = 4.
See [OrbitInsetBoth](A211384Track22OrbitInsetBoth.lean). The second
bound uses a common multiple of 5 below the target with doubling
quotient at least 37 in the large range. The short ranges use
monotonicity, smaller doubling bounds and finite calculations.
For the first inequality even a fixed arbitrarily large coefficient
works eventually by [FiniteOrbitInsetLimit](A211384Track22FiniteOrbitInsetLimit.lean).

For fixed b and positive k, for all sufficiently large x and all
y ≥ 16k with xy ≤ kn one has

    b a(x) a(y) < a(⌊xy/k⌋).

Round x and y up to multiples of 4k, with an odd multiplier on
one side. There is a t ≥ x with 2kt < xy and
Q₂(t) a(x) a(y) ≤ a(2t) a(4k). Apply the uniform doubling bound.
[FiniteOrbitInsetProducts](A211384Track22FiniteOrbitInsetProducts.lean)
gives an actual earlier quotient decrease at an index strictly
below xy/k if the estimate fails.

At a first decrease at pqz with z = rx ≥ 11 and q ≥ 3r the factor
F = a(qx)/gcd(a(qx),a(z)) satisfies

    F > 2 a(⌊qx/(z−1)⌋ + 1).

For any b, uniformly for sufficiently large z and 2 ≤ y with
zy ≤ qx < n, one has F > b a(y). This last statement needs
only the absence of quotient decreases below n. See
[OrbitInsetFree](A211384Track22OrbitInsetFree.lean) and
[FiniteOrbitInsetEnd](A211384Track22FiniteOrbitInsetEnd.lean).
Turning an earlier quotient decrease into a smaller composite unit
step remains open.

After FiniteOrbitMeshSquare and the core modules, run

```sh
for suffix in FiniteOrbitInsetLimit FiniteOrbitInsetProducts FiniteOrbitInsetEnd
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Where the exceptional factor enters the greedy recurrence

Fix r > 0 and a prime q ≥ 2r. Put z = rx, and suppose qx < n
and there is no earlier quotient decrease below n. For every
fixed b,d with d > 0 and all sufficiently large z, uniformly in q,

    a(qx)/gcd(a(qx),a(z)) > b a(qd).

See [FiniteOrbitLayerShift](A211384Track22FiniteOrbitLayerShift.lean).
Apply the product estimate at denominator rd and use the doubling
bound for the remaining small q. Taking d = m! allows us to discard
the contributions from all u ≤ m simultaneously.

In detail, write D = a(z)a(q m!) and E(u) for the gcd of
multiplier(qu) with a(qu)/gcd(a(qu),D). For fixed b ≥ 1, m and k
and sufficiently large z, at least one of the following holds.

* Some u dividing x has E(u) > b.
* For one prime t ≤ b there are k+1 strictly increasing divisors
  u of x forming a divisibility chain. At the j-th member, starting
  at zero, t divides both E(u) and multiplier(qu), and
  j vₜ(b!) < vₜ(a(qu)) − vₜ(D) ≤ (j+1) vₜ(b!).

Every listed u exceeds m. The proof takes the least divisor where
a valuation crosses a threshold, then bounds the modulus using all
proper divisors. See [FiniteOrbitLayerValue](A211384Track22FiniteOrbitLayerValue.lean),
[FiniteOrbitLayerEscape](A211384Track22FiniteOrbitLayerEscape.lean)
and [FiniteOrbitLayerChain](A211384Track22FiniteOrbitLayerChain.lean).

Independently, for primes p,r and x = r^j p^k the exact identity

    Q_p(rx) gcd(Q_p(x),Q_r(x)) = multiplier(prx) Q_p(x)

iterates by [OrbitLayerTail](A211384Track22OrbitLayerTail.lean).
It detects a decrease precisely when the multiplier is less than
the gcd. Neither alternative yet gives a smaller composite unit step.

After FiniteOrbitInsetEnd and the core modules, run

```sh
for suffix in FiniteOrbitLayerEnd FiniteOrbitLayerShift FiniteOrbitLayerSource FiniteOrbitLayerMinimal FiniteOrbitLayerValue FiniteOrbitLayerRun FiniteOrbitLayerAlternative FiniteOrbitLayerEscape FiniteOrbitLayerChain
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A smaller unit step at one of two adjacent indices

Let q = 2j+1 be prime with j ≥ 9, let d = 3j+2, and suppose a unit
step occurs at 2d = 3q+1. Suppose also that

    Q₂(3j) ≤ Q₂(d),    Q₃(q) ≤ Q₃(q−1).

Then 8 a(q−1) ≤ 3 a(3j). If in addition 3 a(3j) < 14 a(q−1), the
two increments ending at d sum to three, so one is a unit step.
The index d−1 is even. Thus if d is composite, we get a genuine
smaller counterexample at d or d−1, with neither 10 nor 25 possible.
See [OrbitJunctionLow](A211384Track22OrbitJunctionLow.lean) and
[FiniteOrbitJunction](A211384Track22FiniteOrbitJunction.lean).

If there is no earlier counterexample, d is prime. Under the two
further bounds Q₃(q−1) ≤ a(q−1) and Q₂(j) ≤ Q₂(3j),
[FiniteOrbitJunctionEnd](A211384Track22FiniteOrbitJunctionEnd.lean)
forces a(d)+a(j) = 3 a(q), Q₃(j)+1 = 3 Q₂(j), Q₂(j) ≡ 3 mod 12,
and j composite, among other restrictions. These are conditional
reductions. The quotient comparisons and the upper growth bound
are still hypotheses.

After FiniteOrbitLayerChain and the core modules, run

```sh
for suffix in FiniteOrbitJunction FiniteOrbitJunctionEnd
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Replacing the two quotient comparisons by a discrepancy bound

At a unit step 2d = tq+1, with t > 1 and q = 2j+1 prime, j > 1,
let K = Q₂(d), U = Q_t(q), G = gcd(a(tj),a(2j)) and Δ = a(d)−a(tj).
Then KΔ ≡ U+1 mod G. If |KΔ−(U+1)| < G, the difference vanishes.
The resulting equality K a(tj) = U a(2j) with coprime K and U
determines lcm(a(tj),a(2j)). The next multiple is too large to
precede a(tq). Consequently

    a(2tj) = M(2tj) = lcm(a(tj),a(2j)),
    Q_t(2j) = U,    Q₂(i) = K  for all tj ≤ i ≤ d.

See [OrbitSeamFlat](A211384Track22OrbitSeamFlat.lean) and
[OrbitSeamBand](A211384Track22OrbitSeamBand.lean). With Prior (2d)
one gets Q₂(j) = K, Q_t(j) = U and, for every r > 1 dividing t,

    a(2rj) = M(2rj) = lcm(a(rj),a(2j)).

See [OrbitSeamDivisor](A211384Track22OrbitSeamDivisor.lean).
Neither the discrepancy bound nor Prior is established in general.

At an arbitrary unit step n > 1 let d divide n and let q ≥ 26 be
a composite divisor of n−1. Put L = a(n)/a(d), U = a(n−1)/a(q).
For any x ≤ d write D = L(a(d)−a(x)), B = gcd(L a(x),U a(q−1)).
[FiniteOrbitSeam](A211384Track22FiniteOrbitSeam.lean) gives a
smaller counterexample at q if D ≤ 2U and U M(q)+1 < D+B.
Indeed, without a unit step at q, the first inequality implies
L a(x) > U a(q−1). This costs at least B, and the greedy
upper bound on the step at q gives D+B ≤ U M(q)+1.

After FiniteOrbitJunctionEnd and the core modules, run

```sh
for suffix in FiniteOrbitSeam
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Quotient losses on a short interval before a prime square

Suppose p is prime, a(p²) = a(p²−1)+1, and
a(p²)−a(p(p−1)) = a(p). For each factorization dx = p−1 with
d,x > 1 put U = Q_d(px), V = Q_d((p+1)x). Then U ≥ V and

    V (a((p+1)x)−a(px)) = (U−V) a(px) + a(p−1).

See [OrbitArcFactor](A211384Track22OrbitArcFactor.lean).
Assume Prior (p²). Equality of U and V forces both to equal Q_d(x),
and the term difference becomes a(x). For odd d, every list of
integers r > 1 whose product divides d satisfies

    a(x) ∏ a(r) ∣ a(p−1).

Repetitions are allowed. See [OrbitArcList](A211384Track22OrbitArcList.lean).
Regardless of parity, if d ≥ 16 then equality would give an i ≥ px
with 2i < p(p−1) ≤ 4i and Q₂(i) < Q₄(x).
Thus V < U for every bounded x once p is sufficiently large.
[FiniteOrbitArcExplicit](A211384Track22FiniteOrbitArcExplicit.lean)
gives a sufficient test involving the height at Q₁₂(x).

More generally fix c ≥ 0 and m > 0. For all sufficiently large p,
if Prior (p²) and a(p²)−a(p(p−1)) ≤ a(p), then

    Q_t(y) + c (a(y)−a(x)) < Q_s(x)

whenever p ≤ x < y ≤ m(p−1), sx ≥ p(p−1) and p(p−1) ≤ ty < p².
Indeed the inset product bound at y²/m² makes Q_t(y) ≥ (c+1)a(y).
The error available between the products is less than a(p).
See [FiniteOrbitArcGain](A211384Track22FiniteOrbitArcGain.lean).
These comparisons use the short interval hypothesis. A quotient
decrease by itself does not establish an earlier composite unit step.

After FiniteOrbitSeam and the core modules, run

```sh
for suffix in FiniteOrbitArc FiniteOrbitArcExplicit FiniteOrbitArcGain
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A prescribed residue for descent to an earlier composite

Suppose a(n)=a(n−1)+1, p is an odd prime properly dividing n,
p−1 divides n−1, and sj=p−1 with s,j ≥ 2. Write X=a(p), Y=X−1,
K=Q_s(j), E=a(j+1), F=a(j), g=E−F. The scale T is determined by

    a(n) = X(YT+1),    a(n−1) = Y(XT+1).

For i dividing n−1 let b > 1 divide both E and a(i)/gcd(a(i),Y).
Then b divides XT+1. Since X=KF+1 we get

    (K−1)T mod b = 1    iff    b/gcd(b,K) divides g−1.

See [OrbitBowExact](A211384Track22OrbitBowExact.lean). Thus the
residue is equivalent to a unit step at j+1 when M(j+1) ≤ b/gcd(b,K).
If j+1 divides n−1, we may choose b=E/gcd(E,Y). Since gcd(E,Y)
divides Kg, the inequality (K M(j+1))² < E guarantees both b > 1
and the required bound. For composite j+1 ≥ 26 this gives descent
with one specified residue and the size test. At n=p² take s=2.
See [FiniteOrbitBowFixed](A211384Track22FiniteOrbitBowFixed.lean).
[FiniteOrbitBowDescent](A211384Track22FiniteOrbitBowDescent.lean)
gives another sufficient condition with a free multiplier u.

For a unit step at p² with p=2j+1 put L=Q_p(p), U=Q_(p−1)(p+1),
D=a(p+1)−X, k=⌊U/X⌋. Then L−U=kD+h where 1 ≤ h ≤ D and

    h X = (U mod X) D + 1,    h=1 iff D divides Y.

If (hK+h−1)(K M(j+1)−1)+1 < E then Q₂(j)=Q₂(j+1), D+1=Kg, and
for r=FT−kE we have 0 < r < E and rD=hF+(h−1)g. In particular
when h=1, D divides F. Here g=1 iff hE ≤ r(2K−1)+1.
See [OrbitBowDouble](A211384Track22OrbitBowDouble.lean),
[OrbitBowReduce](A211384Track22OrbitBowReduce.lean) and
[OrbitBowThreshold](A211384Track22OrbitBowThreshold.lean).

Independently, under Prior (p²), 96 ≤ p and 0 ≤ i < j ≤ p/3,

    Q_(p−j)(p+j) + 2 (a(p+j)−a(p+i)) < Q_(p−i)(p+i).

The product indices are p²−j² and p²−i² in decreasing order, so
there is no width hypothesis. For each fixed c the same comparison
with c replacing 2 holds once p is sufficiently large. See
[OrbitBowHalf](A211384Track22OrbitBowHalf.lean) and
[FiniteOrbitBow](A211384Track22FiniteOrbitBow.lean). These estimates
do not force the required residue or size bound.

After FiniteOrbitArcGain and the core modules, run

```sh
for suffix in FiniteOrbitBow FiniteOrbitBowDescent FiniteOrbitBowFixed
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A full-term test without predecessor alignment

Suppose n > 1, a(n)=a(n−1)+1, d divides n and j+1 divides n−1.
Write X=a(d)=KF+C with F=a(j), E=a(j+1), g=E−F, j ≥ 2,
0 ≤ C ≤ K and K positive. Put L=Q_(n/d)(d) and R=(K−C)L+1.
Then E divides XL−1 and L is coprime to E. Adding R to XL−1 gives
K(F+1)L. Hence

    gcd(E,R) = gcd(E,K(F+1)) = gcd(E,K(g−1)).

See [OrbitDirectRemainder](A211384Track22OrbitDirectRemainder.lean)
and [OrbitDirectLoss](A211384Track22OrbitDirectLoss.lean).
If g > 1, the last gcd is at most gcd(E,K)(M(j+1)−1).
Exceeding that bound forces a smaller counterexample whenever
j+1 is composite and at least 26. The hypothesis only compares
sizes. Success also forces E to divide R since then g=1.
See [FiniteOrbitDirectPartial](A211384Track22FiniteOrbitDirectPartial.lean).

If E divides R but g > 1 then gcd(E,F) divides K and
wE=K(F+1) for some 0 < w < K. This requires F+K ≤ (K−1)M(j+1).
For n=p² with p=2j+1 prime, use d=p, K=Q₂(j) and C=1.
[FiniteOrbitDirect](A211384Track22FiniteOrbitDirect.lean) proves
descent if E divides R and any of these necessary conditions fails.
The size test alone cannot supply the residue.

After FiniteOrbitBowFixed and the core modules, run

```sh
for suffix in FiniteOrbitDirect FiniteOrbitDirectPartial
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A lower bound at prime squares without a width condition

Let p=2j+1 be prime with j > 1. Suppose a(p²)=a(p²−1)+1,
Prior (p²) and Q₂(j) < Q₂(2j). Set X=a(p), Y=a(p−1), K=Q₂(j),
H=a(pj)/(X a(j)). The last quantity is integral because a(j)
divides Y and is coprime to X. Then for some T > H,

    a(p²) = X(YT+1) ≥ XY + K a(pj) + X.

See [OrbitEvenUnified](A211384Track22OrbitEvenUnified.lean).
For even j we get the sharper Q₂(2j) H < K T by comparing
Q₂(2j) to Q₂((p+1)j) along the odd multiplier j+1 and using
Q_(p+1)(j) ≥ Q_p(j)+1.
See [OrbitEvenForce](A211384Track22OrbitEvenForce.lean).
For odd j one can compare Q₂(p) to Q₂(pj) along j.
These bounds allow arbitrary a(p²)−a(p(p−1)).

If a(p²)−a(p(p−1))=X, every x > 1 dividing j satisfies,
with d=(p−1)/x,

    Q_p(x)+X ≤ Q_p(p−1),    Q_d((p+1)x) < Q_d(px).

More generally let d x=p−1, d,x > 1. For any odd r > 1 dividing d,
a single comparison Q_r((p−1)/r) < Q_r(p−1) suffices in place
of the doubling comparison. See [OrbitEvenScale](A211384Track22OrbitEvenScale.lean).
[FiniteOrbitEven](A211384Track22FiniteOrbitEven.lean) gives a
strictly earlier quotient decrease when the bounds fail under
their respective hypotheses. A decrease need not itself be a unit step.

After FiniteOrbitDirectPartial and the core modules, run

```sh
for suffix in FiniteOrbitEven
do
  f=A211384Track22$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A lower bound for every unit step at a power

Write X=a(p) with p prime. Let b,i,d be positive integers with
4b² ≤ p, put h = 2^d and suppose (i+1)h ≤ k+1. If the step at p^k
is a unit, then

    b^(2(h−1)) a(p^i)^h X^(k+1−(i+1)h) < a(p^k).

There is no assumption on the prime factors of the terms.
At k=(i+1)h−1 this even holds without the unit step. A prime q
between x and 2x gives coprime terms at q−1 and q. Their product
divides a(q(q−1)), so a(x)² < a(4x²). Apply this with x=b p^i,
iterate at 2i+1 and use the unit step to handle the remaining
exponents. See [PowerAll](A211384Track22FinitePowerAll.lean).

### The square jump in a prime-power term

Let p ≥ 7 be prime and k ≥ 3. Suppose p^k is the least composite
unit step other than 10 and 25, and a(p^k) is a prime power.
Then k=2i+1. For g=a(p²)−a(p²−1) there are integers m≥2 and z with

    1 < g,   g ∣ X,   a(p²) = g X^m,   a(p^k) = X^z,
    z ≥ mi+2.

The bound improves to **z ≥ mi+3** if k ≥ 5 and g=X, or if k
is composite and g² > X. [PowerFirst](A211384Track22FinitePowerFirst.lean)
states the alternative in the original array notation. It leaves
larger exponents open.

* [PowerPeriod](A211384Track22FinitePowerPeriod.lean) obtains g by
  reducing modulo X−1, allowing the full jump X. The predecessor
  equals g(X^m−1). The factor X^m−1 is coprime to the term at each divisor of p^k.
  Thus attaching a pair of copies of p to a multiple of p increases
  its term by a factor at least X^m. See
  [PowerHalfGain](A211384Track22FinitePowerHalfGain.lean).
* At p⁵ the prime comparison gives a(p⁵)>a(p²)². Iterating in pairs
  yields a(p^(2i+1)) > g² X^(mi) for i ≥ 2 even without a unit step.
  See [PowerStrict](A211384Track22FinitePowerStrict.lean).
  For composite k, split at a proper divisor 2j+1. Its predecessor
  p^(2j+1)−1 divides p^k−1. The two factors of the index then give
  a(p^k) ≥ g² X^(mi) by [PowerSplit](A211384Track22FinitePowerSplit.lean).

Two further consequences of the same comparisons apply to composite
bases. If a(d)=gR and a(d−1)=g(R−1) with d,R>1 and g>0, then equality
a(d^k)=gR^k forces the term gR^j and jump g at every d^j for 1≤j≤k.
See [PowerSquare](A211384Track22FinitePowerSquare.lean) and
[PowerTower](A211384Track22FinitePowerTower.lean). If x,d≥3 and
a(xd)=r^s with r prime, then r^j a(xd) ≤ a(x)a(d) forces r^j
to divide both jumps and every a(i) with 0<i<d and r a(i)≥a(d),
and likewise on the x side. See [PowerLoss](A211384Track22FinitePowerLoss.lean)
and [PowerTest](A211384Track22FinitePowerTest.lean).

Independently, let p,b>1, b=(p−1)T+1 and H=pT+1. If pb gives a
unit step, J=a(b)−a(b−1)>1 and J a(pb) ≤ a(T)a(b), then H is
composite and a(H)−a(H−1)>J. Both indices immediately before
b and H are multiples of T. Comparing the two endpoint products
modulo a(T) gives the strict inequality in
[PowerGeometric](A211384Track22FinitePowerGeometric.lean).

After FiniteOrbitEven and the core modules, run

```sh
for suffix in Loss Test Square Tower Period HalfGain Split Geometric Strict All First
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Repeating a divisor and excluding equality at the cube

Suppose n has a unit step and a(n) is a prime power. If d ≥ 3,
d−1 divides n−1 and x d^i divides n with x positive, then

    a(x) a(d)^i ∣ a(x d^i).

Apply the predecessor test at every multiplication in
[PowerRepeat](A211384Track22FinitePowerRepeat.lean). In particular,
for n=p^k and X=a(p) with p prime, p≥7, if a(p²)=g X² with
jump g dividing X and a(n)=X^(k+1), then g^i ≤ X whenever
k=(2j+1)i and j,i≥1.

At a first exception n=p⁹ with **a(p⁹)=X¹⁰=r^s** for a prime r,
[PowerNinthEnd](A211384Track22FinitePowerNinthEnd.lean) gives

    1 < g,    a(p²) = g X²,    r g X³ ∣ a(p³),    (r g)³ ∣ X.

In particular r⁶ divides X. The extra factor r comes from excluding
a(p³)=g X³. In that case [PowerShort](A211384Track22FinitePowerShort.lean)
forces h = a(p³)−a(p³−1) = (g−y)X+y with 1≤y≤g. Put B=g X³−h.
Now g³ divides X by the repeated divisor test, so write X=E g³.
As B divides X¹⁰−1, we have E h³=z B+1 with z positive.
The case y=g gives a contradiction modulo g. Otherwise
z<E g(g−y), whence 1<E y³+zy<X. Yet this expression is 1 modulo X.
See [PowerNinth](A211384Track22FinitePowerNinth.lean) and
[PowerNinthStep](A211384Track22FinitePowerNinthStep.lean).
The conclusion allows larger cube terms and larger ninth powers.

After FinitePowerFirst and the core modules, run

```sh
for suffix in Repeat Short Ninth NinthStep NinthEnd
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Quotients at every proper divisor of an exact product

[PowerCrossings](A211384Track22FinitePowerCrossings.lean) considers
p ≥ 3 prime, x positive and a(x) coprime to a(p−1). If x < y,
a(y) divides a(px) and 0 < px mod y ≤ x, then
a(px) ≥ (a(p)+1)a(x). The last multiple of y before px lies
at or after (p−1)x and costs at least a(y) more. If px and y
divide n, y ≤ px and a(n) is a power of a prime r, the same
remainder test gives r a(p)a(x) dividing a(px) without assuming
coprimality or a unit step.

Write Q(c,x) = a(cx)/a(x). Assume n is odd and positive, its
increment is one, each prime p dividing n has p−1 dividing n−1
and a(uv) = a(u)a(v) whenever uv divides n. Then

* If px divides n, p is prime and c divides p−1, then
  a(c) divides Q(c,x) and Q(c,x) divides a(p−1).
  Also Q(c,x) divides Q(c,z) whenever x divides z and z divides n.
* If n = xy and y > 1, then Q(c,x) divides a(x)−1 for every
  common divisor c of the p−1 for primes p dividing y.
  In particular **Q(2,x) divides a(x)−1 for every proper divisor x**.
* For every proper prime divisor q, Q(2,q) divides a(p−1) for
  **all** primes p dividing n, including q itself.

[PowerCommon](A211384Track22FinitePowerCommon.lean) first forces
equality at (p−1)x. In [PowerOmitted](A211384Track22FinitePowerOmitted.lean)
all omitted prime terms are one modulo Q(c,x), so a(y) and a(n)
are both one modulo that quotient. These conclusions do not
require a(n) to be a prime power.

[PowerUniversal](A211384Track22FinitePowerUniversal.lean) also
gives a test without the exact product assumption. If p ≥ 3 is prime,
x > 0, a(x) is coprime to a(p−1) and c divides p−1, put
D = Q(c,x)/gcd(Q(c,x),a(p−1)). Then Q(p,x) ≥ D(a(p)−1)+1.
The factor D must divide the multiplier of a(p−1)a(x) at (p−1)x.
This permits large multipliers and does not imply descent by itself.

After FinitePowerNinthEnd and the core modules, run

```sh
for suffix in Crossings Common Omitted Universal
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact products with a prime-power term force a prime square

[PowerExclude](A211384Track22FinitePowerExclude.lean), theorem
`ExactFactors.classification`, eliminates the alternative with
at least 38 primes in Reflect19Progression. Let n be an odd
composite with a unit increment and no earlier composite unit
increment except 10 and 25. Suppose

* p−1 divides n−1 for each prime factor p,
* a(xy) = a(x)a(y) whenever xy divides n, and
* a(n) = r^s for a prime r.

Then **n = p² and a(n) = a(p)²** for some prime p.
This proves descent for all other composite indices under the
three hypotheses. It leaves the square case and does not assert
that every least counterexample satisfies the hypotheses.

Write a(p) = r^e. Each e divides s by the congruence at p−1.
If pq is a proper divisor with p ≤ q prime and a(q) = r^f, then
e cannot divide f. Otherwise a(p−1) divides a(q−1), forcing
a unit increment at pq. [PowerEarlier](A211384Track22FinitePowerEarlier.lean)
checks both exceptional indices and repeated factors.

For p < q write n = pqy. Let m = q mod (p−1). The interval
from (q−1)py to n spans a(p)a(y) in value. At n−my the term
is a multiple of a(p−1)a(y). The increase from there to n must be

    r^(f mod e) a(y) = r^(s−e(⌊f/e⌋+1)).

Indeed it is positive, at most (a(p)−1)a(y), and its residue is
fixed modulo that same quantity. See
[PowerAdvances](A211384Track22FinitePowerAdvances.lean),
[PowerCarry](A211384Track22FinitePowerCarry.lean) and
[PowerOrder](A211384Track22FinitePowerOrder.lean).

For any three prime factors p < q < t, fix p and apply this identity
to q and t. The two lengths are distinct since (q mod (p−1))/q
and (t mod (p−1))/t are nonzero fractions with different prime
denominators. Strict growth now forces the two floors to differ.
If a(t) = r^g, then **2e ≤ g**.
See [PowerCollision](A211384Track22FinitePowerCollision.lean).

Pairing exponents in decreasing order gives s < 4G for the
maximum exponent G. Since G divides s and G < s, the multiplier
is a prime b equal to 2 or 3. Every other exponent divides bG
but does not divide G, hence has more copies of b than G.
Their sum (b−1)G cannot have that property. See
[PowerList](A211384Track22FinitePowerList.lean) and
[PowerBudget](A211384Track22FinitePowerBudget.lean).

Separately [PowerSpacing](A211384Track22FinitePowerSpacing.lean)
proves 2x < y for any two divisors x < y satisfying a(x) ∣ a(y)
under the first two hypotheses alone, without minimality.
[PowerPacking](A211384Track22FinitePowerPacking.lean) deduces
2^τ(n) ≤ n+1 for a prime-power term, also without minimality.

After FinitePowerUniversal and the core modules, run

```sh
for suffix in Spacing Packing Advances Carry Order Earlier Collision List Budget Exclude
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Extra powers from a short exponent range

Let n be positive and odd with a(n) = r^s, r prime.
For x dividing n put w(x) = logᵣ a(x) and write

    E(x) = w(x) − ∑ w(p),

summing over prime factors of x with multiplicities. Then E is
nonnegative and nondecreasing under divisibility.
See [PowerExcess](A211384Track22FinitePowerExcess.lean).

Take distinct prime factors p < q < t with a(t) < a(p)² and
write n = pqtx. Then E(n) exceeds E(qx) or E(tx), so

    r a(p)a(q)a(t)a(x) divides a(n).

More generally let L be a strictly increasing list of k primes,
n = x ∏ L and suppose w(t) < 2w(p) for all p,t in L. Then

    E(n) ≥ E(x) + ⌊(k−1)/2⌋       for k ≥ 1.

The cofactor x can contain the same primes. These results have
**no unit-step, alignment or minimality hypothesis**.

For the proof, if E(n) = E(tx), the increase over the last
(q mod (p−1))tx positions equals r^(s−2w(p)). The same formula
with q,t exchanged holds if E(n) = E(qx). The lengths differ,
so at least one deletion of two primes lowers E. Repeat on the
remaining list. See [PowerTerminal](A211384Track22FinitePowerTerminal.lean),
[PowerTripleGrowth](A211384Track22FinitePowerTripleGrowth.lean)
and [PowerGroups](A211384Track22FinitePowerGroups.lean).

At a unit step, a(d) divides r^E(n)−1 whenever d divides every p−1.
At a least counterexample with p−1 dividing n−1 for each p and n
not a prime square, E(n) is positive, so r^E(n) ≥ a(d)+1.
See [PowerExponentFloor](A211384Track22FinitePowerExponentFloor.lean).

Independently, if E(n)=0 and no earlier composite unit step occurs
except 10 and 25, s < 4w(t) at the largest prime factor t of n > 1.
[PowerEdges](A211384Track22FinitePowerEdges.lean) and
[PowerUnaligned](A211384Track22FinitePowerUnaligned.lean) prove
the bound without requiring any alignment or a unit step at n.

After FinitePowerExclude and the core modules, run

```sh
for suffix in Edges Unaligned Excess Terminal TripleGrowth Groups ExponentFloor
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Extra powers from the prime indices alone

Use the same notation with n positive and odd and a(n) = r^s for
a prime r. If n = x ∏ L for a strictly increasing list L of k ≥ 1
primes in [P,2P], then

    E(n) ≥ E(x) + ⌊(k−1)/2⌋.

There is no restriction on the terms at these primes. More generally
for p ≤ q < t prime and n = pqtx, let c divide q−1 and t−1.
If t ≤ cp then E(n) exceeds E(px) or E(tx). Otherwise Q(c,px)
divides both a(q)−1 and a(t)−1. Since a(q) divides a(t), this gives
Q(c,px)a(q) < a(t). Multiply by a(px) and use a(tpx) = a(p)a(tx)
to obtain a(cpx) < a(tx), a contradiction. See
[QuotientComparison](A211384Track22FinitePowerQuotientComparison.lean),
[ShortPrimes](A211384Track22FinitePowerShortPrimes.lean) and
[ShortPrimesList](A211384Track22FinitePowerShortPrimesList.lean).

There is a second criterion for p < q with n = pqx. Put m = q mod (p−1),
e = w(p), f = w(q), j = e(⌊f/e⌋+1). If E(n) = E(x) then

    a(n−mx) = r^(s−j) (r^j−1).

This extends the terminal location to all exponent ratios, including
multiples. For two prime pairs whose deletion preserves excess, a
strictly smaller distance mx forces a strictly larger j. In particular,
for n = pqty and p < q < t prime, E(n) exceeds E(qy) or E(ty) whenever
(q mod (p−1)) t ≤ (t mod (p−1)) q. See
[QuotientPosition](A211384Track22FinitePowerQuotientPosition.lean),
[QuotientOrder](A211384Track22FinitePowerQuotientOrder.lean) and
[QuotientResidue](A211384Track22FinitePowerQuotientResidue.lean).

For any prime divisor t of n, if t−1 divides n−mx, then w(t) must
divide j. This is impossible for t=q or for a(t) ≥ a(q)², since
f < j < 2f. Thus q−1 dividing (p−m)x suffices for E(n) > E(x).
See [QuotientAvoid](A211384Track22FinitePowerQuotientAvoid.lean)
and [QuotientObstruction](A211384Track22FinitePowerQuotientObstruction.lean).
The criteria give exponent growth. They do not establish a smaller
counterexample on their own.

After FinitePowerExponentFloor and the core modules, run

```sh
for suffix in QuotientPosition QuotientOrder QuotientAvoid QuotientObstruction QuotientResidue QuotientComparison ShortPrimes ShortPrimesList
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Simultaneous losses before an exact square

Let p ≥ 7 be prime with X = a(p) prime and a(p²) = X². Assume
there is no earlier composite unit step except 10 and 25. For
0 < i < p write R(i) = a(ip)/(Xa(i)), an integer by coprimality.
Then R(3) > 1. Indeed, equality would give a(3p) = 4X and
a(3(p−1)) = 4(X−1). Divisibility by three at 3p−1 then forces a
unit step at 3p. Also R(p−1) = 1.

Let j be the first i ≥ 3 with R(i) = 1.
[FirstReturn](A211384Track22FinitePowerFirstReturn.lean),
[ReturnSupport](A211384Track22FinitePowerReturnSupport.lean),
[ReturnCycle](A211384Track22FinitePowerReturnCycle.lean) and
[SquareReturn](A211384Track22FinitePowerSquareReturn.lean) prove

* a(j) = M(j) > 2a(j−1).
* For **every** prime v dividing j, writing z=j/v gives z ≥ 3 and
  Q(v,z) = R(z) Q(v,pz) ≥ 2 Q(v,pz).
* Every prime r dividing R(z) is absent from Q(w,j/w) for some
  different prime divisor w of j. Otherwise r a(d) would divide
  a(j) for every proper divisor d, contradicting a(j) = M(j).

In particular j has at least two distinct prime factors. These
simultaneous quotient decreases are necessary for this branch,
and do not themselves imply another unit step.

### The common gap at earlier primes

Continue to assume p and X prime with a(p²) = X². Put

    B = lcm(Q(2,p), a(2(p+1))/gcd(a(2(p+1)), X+1)).

For any collection of k odd primes s < p with X+1 < 2a(s),
**2kB < X−1**. For each such s, B divides X−a(s) and

    a(p+1) divides (X−a(s)) (a(p+1)−X−1).

No minimality hypothesis is needed. Indeed a(ip) = Xa(i) for
every i < p with 2a(i) ≥ X. The interval from (s−1)p to sp has
width X in value. The two interior terms at (s−1)(p+1) and
s(p−1) are forced to equal (a(s)−1)(X+1) and a(s)(X−1).
Thus B divides each a(s)−1, including X−1 by the square endpoint.
See [SquarePlateau](A211384Track22FinitePowerSquarePlateau.lean),
[SquareNeighbor](A211384Track22FinitePowerSquareNeighbor.lean)
and [SquareGaps](A211384Track22FinitePowerSquareGaps.lean).

For arbitrary X the same gap divisibility holds at s if a(s−1)
is coprime to X and X−a(s) ≤ a(s)/gcd(a(s),X). The latter follows
from (X−a(s))² ≤ a(s). For X a power of a prime r, it suffices
that X−a(s)+1 < r. See [SquareUpper](A211384Track22FinitePowerSquareUpper.lean)
and [SquareEarlier](A211384Track22FinitePowerSquareEarlier.lean).

After FinitePowerShortPrimesList and the core modules, run

```sh
for suffix in FirstReturn ReturnSupport ReturnCycle SquareReturn SquarePlateau SquareNeighbor SquareGaps SquareUpper SquareEarlier
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two constraints on large terms before an exact square

Let p ≥ 7 be prime and a(p²) = X² with X = a(p). For an odd prime
t < p with 2a(t)a(t−1) ≥ X², coprimality of consecutive values
forces a(t(t−1)) = a(t)a(t−1). Hence Q(2,t−1) ≤ Q(2,t).

Now suppose X is prime. For every odd prime s ≤ p with X+1 < 2a(s)
we have Q(2,s) | X−1 and Q(2,s−1) | X+1. In particular **any**
two such primes s and t satisfy gcd(Q(2,s),Q(2,t−1)) | 2. If s < p
and 4a(s) ≥ 3X+4, the rise Q(2,s−1) < Q(2,s) is strict and
lcm(B,Q(2,s)) ≤ X−a(s) for B from the preceding section.
See [SquareConvexity](A211384Track22FinitePowerSquareConvexity.lean),
[SquareFour](A211384Track22FinitePowerSquareFour.lean) and
[SquareSpread](A211384Track22FinitePowerSquareSpread.lean).

Suppose s,t,p are odd primes in arithmetic progression with positive
difference i, i² < t and 2a(s) > X+1. Put U = X−a(t), V = a(t)−a(s).
Comparing the exact product at t(t−1) with the values at (s−1)p
and sp yields

    V ≤ U,     U−V = floor(U(U+1)/X),     B | U−V.

If i > 1 and (i+1)² < t, comparison with s(p−1) and (s−1)(p+1)
also gives X−a(s) < U(U+1) mod X < a(s)−1. These restrictions
permit U = V and do not guarantee a progression of high terms.
See [SquareMiddle](A211384Track22FinitePowerSquareMiddle.lean),
[SquareRound](A211384Track22FinitePowerSquareRound.lean) and
[SquareProgression](A211384Track22FinitePowerSquareProgression.lean).

After FinitePowerSquareEarlier and the core modules, run

```sh
for suffix in SquareMiddle SquareRound SquareProgression SquareConvexity SquareFour SquareSpread
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Comparing every divisor before a prime-square unit step

Let p be an odd prime, X=a(p), Y=X−1. At any unit step at p²
we have a(p(p−1))=YXc, a(p²−1)=Y(XH+1) for 1≤c≤H. No bound
on the width or restriction on the prime factors of the terms
is needed in the following test. For **every** mj=p−1 put

    k = Q_j(p),     D = a(j(p+1))−a(jp),
    u = Q_m(jp),    v = Q_m(j(p+1)).

Then vk ≤ YH. For T=YH−vk we have

    vD = Y+XT,     Y(HD−k) = T(kX+D).
    g a(j(p+1)) divides (HD−k)(k+D) for every g dividing k and D.

Both k and D are multiples of a(j). Thus either k=HD and vD=Y
or **Y a(j) k < (HD−k)(k+D)**. In the latter case H=1 gives
D² > k²+Y a(j) k ≥ X a(j)². In fact D²−k² is then a multiple
of a(j)a(j(p+1)). See [BandSplit](A211384Track22FinitePowerBandSplit.lean),
[BalanceDifference](A211384Track22FinitePowerBalanceDifference.lean),
[BalanceGap](A211384Track22FinitePowerBalanceGap.lean) and
[BalanceCancellation](A211384Track22FinitePowerBalanceCancellation.lean).

### Individual jumps when c equals H

Write V=Q₂((p²−1)/2). If V does not divide H+1, **every even m**
with mj=p−1 forces a jump in (jp,j(p+1)] at some t with

    a(j)² < H(a(t)−a(t−1)),     a(t) ≤ v M(t).

These intervals are disjoint for distinct j. Indeed Q_m is
nonincreasing there. Its last value is divisible by V, which divides
XH+1. Constancy would also give V | Y. At the last strict drop we
have a(t−1) < v(a(t)−a(t−1)). See [SquareBand](A211384Track22FinitePowerSquareBand.lean),
[SquareFalls](A211384Track22FinitePowerSquareFalls.lean) and
[SquareBill](A211384Track22FinitePowerSquareBill.lean).

Even without the restriction on V, if Q_m stays constant with value
C on [jp,j(p+1)] then H a(j) divides Q_j(p). At H=1 this gives
Y=C Q_j(p) and a(j(p+1))=Q_j(p)(X+1). For each ld=j, either
the corresponding quotient at scale ml is also constant, or

    C Q_d(p)² < a(t)−a(t−1)    for some dp < t ≤ d(p+1).

The strict branch is compulsory if a(p+1)/gcd(a(p+1),X+1)
does not divide Q_d(p). See [BandFlat](A211384Track22FinitePowerBandFlat.lean),
[BandChain](A211384Track22FinitePowerBandChain.lean),
[BandSharp](A211384Track22FinitePowerBandSharp.lean) and
[BandStrict](A211384Track22FinitePowerBandStrict.lean).
The estimates allow multiple large jumps and do not exclude all
prime-square unit steps.

After FinitePowerSquareSpread and the core modules, run

```sh
for suffix in BandFall BandCost BandSupport SquareBand SquareFalls SquareBill BandFlat BandLeft BandRight BandAnchors BandAmplify BandSharp BandStrict BandChain BandEnd BandPeak BandSplit BalanceDifference BalanceUnit BalanceGap BalanceCancellation
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Descent using two divisors on opposite sides of the step

Assume n > 1, a(n) = a(n−1)+1. Let jx divide n and y divide n−1
with z < x and jx < y. Put

    X=a(x),   F=X−a(z),    k=a(jx)/X,   D=a(y)−a(jx),
    L=a(n)/X, v=a(n−1)/a(y), T=L−vk.

Then T>0 and XT=vD+1. For **any** split L=Ha(z)+r with
nonnegative H and r,

    HD(D+kF) + a(y)kT = k(Dr+k) + a(y)HD.

If HD(D+kF) and k(Dr+k) differ by less than a(y), then HD=kT.
Since D and T are coprime, D divides k, so D divides both a(jx)
and a(y). These divide consecutive terms, hence D=1 and jx=y−1.
For composite y ≥ 26 this gives a smaller counterexample.
There is no condition on the divisors of x−1. Existence of a
suitable pair satisfying the strict bound remains open.

See [BalanceDivisor](A211384Track22FinitePowerBalanceDivisor.lean),
[BalanceGrid](A211384Track22FinitePowerBalanceGrid.lean),
[BalanceSupply](A211384Track22FinitePowerBalanceSupply.lean)
and [BalanceFinal](A211384Track22FinitePowerBalanceFinal.lean).

After FinitePowerBalanceCancellation and the core modules, run

```sh
for suffix in BalanceDivisor BalanceGrid BalanceSupply BalanceFinal
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A cube and the jump at the cyclotomic factor

Let p ≥ 7 be prime. Assume p³ is a unit step with no earlier
composite unit step except 10 and 25. Put X=a(p), Φ=p²+p+1 and
D=a(Φ)−a(Φ−1).

**When a(p³) is a prime power**, write a(p²)=gX^m, a(p³)=X^z as in
PowerFirst. If D ≤ g then **2z ≥ 3m+2**, with 2z ≥ 3m+3 when g=X.
In particular when X and Φ are both prime, a(p³)² ≥ a(p²)³.
See [CubePrime](A211384Track22FinitePowerCubePrime.lean).

Write k=z−m−1, S=X^k, C=X^m, XZ=a(Φ−1), b=a(p³−1)/a(Φ).
For k<m there are positive integers t,u such that

    bD+1=Xt,    bZ+t=CS,    a(p³−p)=Xu(C−1),    u≤S,    Z | u(C−1).

It follows that Z divides u|S−t|, and XS² ≤ gC forces t ≥ S
and then D>g. If t>S we get g(XS²+gC)<XS²D. At t=S we have
u=S, b divides X^gcd(m,k+1)−1, and gcd(a(p+1),X−1) divides mD.
See [CubeThreshold](A211384Track22FinitePowerCubeThreshold.lean)
and [CubeGrowth](A211384Track22FinitePowerCubeGrowth.lean).

**For arbitrary terms**, suppose a(p³)=X a(p²). Comparing the multiples
of p(p−1) at p³−p² and p³−p gives

    a(p(p−1))=X(X−1)u,   u | X,   Xu | a(p²),
    a(p²)=a(p²−1)+X,     a(p³)=a(p³−p)+X².

In fact u divides the square jump even without a unit step when
a(p²) is coprime to X−1. See [CubeGcd](A211384Track22FinitePowerCubeGcd.lean).
For v=a(p³−p)/a(Φ−1) we have 1 ≤ b ≤ v < X and

    bD+1=X²+(v−b)a(Φ−1).

Thus **D>X**, Φ is composite and M(Φ)>X. If D≤X+Q_p(p)
then b=v, bD=X²−1 and either D=X+1 or (D−X)(D−X+1)>X.
[CubeStrict](A211384Track22FinitePowerCubeStrict.lean) proves both bounds.

At D=X+1 there is a positive H with 3 | H, a(p+1) | XH,
a(p²)=X((X−1)H+1) and a(Φ−1)=X²H. For every i in [p²,Φ]
we have a((p−1)i)=(X−1)a(i). If a(p²)=X^(m+1), then 3 | m
and if also 3 | p−1 then 4 | m+2. See
[CubeIdentity](A211384Track22FinitePowerCubeIdentity.lean),
[CubeCofactor](A211384Track22FinitePowerCubeCofactor.lean)
and [CubeEnd](A211384Track22FinitePowerCubeEnd.lean).
These tests leave the large jumps and multipliers open.

After FinitePowerBalanceFinal and the core modules, run

```sh
for suffix in CubeBridge CubeBalance CubeWindow CubeThreshold CubeAlignment CubeRoot CubePrime CubeGrowth CubeEqual CubeTerms CubeGcd CubeTests CubeNext CubeStrict CubeIdentity CubeCofactor CubeEnd
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Descent tests around a prime cube

Write Q(m,x)=a(mx)/a(x). Suppose p≥7 is prime, p³ is a unit step
and no earlier composite has a unit step except 10 and 25.
Let X=a(p), Q(p,p²)=X+h and assume **h²≤X**. Then

    Q(p,p²−1)=X,    4 Q(p,3) ≥ 5X.

In particular there is an earlier strict decrease from Q(p,x)
to Q(p,rx) with 3 | x, r prime and rx | p²−1. This decrease
alone does not imply a smaller counterexample. Write
J=a(p²)−a(p²−1). The key inputs are (X+h)J ≡ 1 mod X−1
and X | dJ for d=Q(p,p²−1)−X. For h>0, if d>0 then
(h+1)J=X and d=h+1, contradicting strict increase. See
[ProductTransfer](A211384Track22FinitePowerProductTransfer.lean)
and [ProductDescent](A211384Track22FinitePowerProductDescent.lean).

If Φ=p²+p+1 is **prime**, then h>0. Put δ=a(p+1)−X. We get

    h(h+1)a(p²) < X³,    a(p(p−1)) ≤ X(X−1)(h²+1),
    h < δ,                 a(p+1) ≤ (δ+1)h(δ+1−h).

No prime power hypothesis on any term is needed. In fact these
inequalities only require a unit step at Φ. Write a(p²)=XB,
a(Φ−1)=XZ, T=Z−B. The quotients Q(p−1,Φ) and Q(p−1,Φ−1)
are X−1 and X−1−h respectively. Hence

    hT+1=J,     (X−1)T+1=(h+1)B,     a(p+1) | (h+1)Z.

For (h+1)J=β(X−1)+1 we have 1≤β≤h and a(p+1) divides the
positive integer (δ+1)(βδ−h(β−1)). See
[ProductUpper](A211384Track22FinitePowerProductUpper.lean)
and [ProductLoss](A211384Track22FinitePowerProductLoss.lean)
for the explicit descent statements. The tests leave large multipliers,
composite Φ and large jumps open.

### A test for arbitrary odd products

Let p,z≥3 be odd with z composite and z≥26. Suppose pz is a unit
step. Put L=p(z−1)/2, R=(pz−1)/2, U=a(z−1), J=a(z)−U,
D=a(R)−a(L), q=Q(p,z), w=Q(p,z−1), v=Q(2,L), b=Q(2,R).
If D≤J, each of the following implies a smaller counterexample.

* wb≤vq.
* q(qJ−bD−1)≤U.
* qJ≤U and either q≤w or b≤v.

See [ProductTower](A211384Track22FinitePowerProductTower.lean),
which also allows scales other than 2. No existence claim for a
factorization meeting these inequalities is made.

After FinitePowerCubeEnd and the core modules, run

```sh
for suffix in ProductChain ProductDivisors ProductPrime ProductOdd ProductSquare ProductRoot ProductInitial ProductMultiple ProductStep ProductJoint ProductTower ProductTransfer ProductPower ProductFloor ProductDescent ProductEnd ProductHigher ProductBounds ProductSharp ProductUpper ProductFixed ProductCover ProductThrice ProductLoss
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A descent test using values through twice the base prime

Write X=a(p), Φ=p²+p+1 and Q(j,i)=a(ji)/a(i). Let p≥7 be prime
and suppose p³ is a unit step with Q(p,p²)=X+h for h≤2. When Φ
is prime, **any failed condition** below gives a smaller composite
unit step other than 10 and 25.

    h=1,    p ≡ 11 mod 12,    16 | X,    27 | X−1,
    2a(p+1) | X(X−1),
    Q(2,p−1) < Q(2,p),        gcd(Q(2,p−1),Q(2,p))=1,
    Q(2,p) | X−1,              Q(2,p−1) | (X−2)(X/4).

See [ProductLock](A211384Track22FinitePowerProductLock.lean),
theorem `cube_early_descent`. No prime factorization of a sequence
value is assumed. The simultaneous conditions remain open.

Here is the argument assuming no earlier exception. Write
B=Q(p,p), XZ=a(p(p+1)). The congruence at p−1 rules out h=2
even without the hypothesis on Φ. Now h=1, so the equations in
the preceding section force

    4B=X²−3X+4,      4Z=X(X−1),      2J=X,     a(p²−1)=(X−2)Z.

Since 24 divides p²−1, the last term is a multiple of a(24)=216.
This forces 16 | X and 27 | X−1. The overlap multiplier at
p(p−1) must equal one. See
[ProductSmall](A211384Track22FinitePowerProductSmall.lean).
The square multiplier B is coprime to both X and X−1.
For each j | p−1 we get Q(j,p) | Q(j,p²) | X−1, whereas for
i | p+1 we have Q(i,p−1) | (X−2)(X/4). See
[ProductScaled](A211384Track22FinitePowerProductScaled.lean)
and [ProductCenter](A211384Track22FinitePowerProductCenter.lean).

### Simultaneous quotient decreases

Under the same hypotheses with no earlier exception, take
cj=p−1, c,j>1. Write S=jp², L=jp(p+1), R=jΦ. Then

    Q(c,S) > Q(c,L) > Q(c,R).

The endpoint quotients divide X−1 and the middle one divides X−2.
Each interval (S,L] and (L,R] contains a strict decrease with
a(t−1)<Q(c,t)(a(t)−a(t−1)). The complementary quotients
x=Q(j,p²), y=Q(j,p(p+1)), z=Q(j,Φ) satisfy

    x<y<z,    y(x−1) ≤ (X−2)(y−x),    z(y+1) ≤ (X−1)(z−y).

For j=2 we have 6 | z−x. If 2Φ−1 is also prime, z≤y+2 and
z(y+1)≤2(X−1). See
[ProductOne](A211384Track22FinitePowerProductOne.lean) and
[ProductFinal](A211384Track22FinitePowerProductFinal.lean).

For arbitrary h>0 with h²≤X and **no condition on Φ**, if
X(X+h)J≤a(L), then a(R)−a(L)>J+a(L)/(X(X+h)).
[ProductGap](A211384Track22FinitePowerProductGap.lean) uses
the absolute discrepancy at both ends of the interval, which
works for either order of the two jumps.

After FinitePowerProductLoss and the core modules, run

```sh
for suffix in ProductDouble ProductFourth ProductGap ProductStrict ProductDrop ProductCone ProductSecond ProductAll ProductEight ProductSmall ProductLimit ProductOne ProductClose ProductPrice ProductFinal ProductSplit ProductScaled ProductCenter ProductLock
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Last multipliers without the cyclotomic hypothesis

Let p≥7 be prime, X=a(p) and Q(p,p^k)=X+h. Suppose p^(k+1)
is a unit step. There is **no assumption** of minimality or
primality of any sequence value or of p²+p+1.

* h+1 is coprime to X−1. In particular h is never 2 modulo 3.
* Odd h requires even X, p ≡ 11 mod 12 and odd exponent k+1.
  For even exponent, h is either 0 or 4 modulo 6.
* At h=1 the jump at p^k is X/2 modulo X−1.
  At the cube this gives **2(a(p²)−a(p²−1))=X**. Hence
  2a(p²−1)=X(2Q(p,p)−1). Since 216 divides a(p²−1), we get
  16 | X even when p²+p+1 is composite.

See [ProductParity](A211384Track22FinitePowerProductParity.lean),
[ProductHalf](A211384Track22FinitePowerProductHalf.lean) and
[ProductUnit](A211384Track22FinitePowerProductUnit.lean).
These are necessary conditions, leaving the unrestricted case open.

After FinitePowerProductLock and the core modules, run

```sh
for suffix in ProductParity ProductHalf ProductUnit
do
  f=A211384Track22FinitePower$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Numerical check of the cube neighbor condition

Run `python3 cube211384.py 1200000` from this directory. Among the
92,935 primes from 7 through 1,200,000, exactly 60 satisfy both
16 | a(p) and 27 | a(p)−1. **None** of the 92,935 satisfy

    2a(p+1) | a(p)(a(p)−1).

The check uses terms only through 1,200,001. By the necessary
condition in `cube_early_descent`, this rules out a first exception
in this base range when h≤2 and Φ is prime, subject to the numerical
computation. The computation is separate from the Lean proof. It
does not check all composite indices up to the cube of the limit.

### Losses on four specified prime-power chains

Write Q_b(x) = a(bx)/a(x), R_b(j) = Q_b(b^j). Suppose b ≥ 2, i ≥ 1 and

    c a(b^(i+1)) < R_b(i)^(i−1).

Then for any x,y ≥ b^i with a(xy) ≤ c a(x) a(y), some j ≥ i has
b^(j+2) ≤ xy and R_b(j+1) < R_b(j). In fact j+1 is strictly below
⌊log_b x⌋ + ⌊log_b y⌋. Only comparisons on the single sequence of
powers of b enter the proof. Without such a fall, first compare
the i−1 ratios after i to R_b(i), then increase one exponent at a time.

[ActualSpike](A211384Track22ActualSpike.lean) proves this for
arbitrary b. [ActualRow](A211384Track22ActualRow.lean) checks a
table through 4096 by the greedy recurrence, using the prime
divisors of each index to recover the exact modulus. The hints
and values are verified in Lean. [ActualGreedy](A211384Track22ActualGreedy.lean)
gets the following coefficients.

| b | i | c |
| --- | --- | --- |
| 2 | 11 | 100702177629666409238885694962316 |
| 3 | 5 | 321726 |
| 3 | 6 | 196307048788 |
| 5 | 4 | 10182802539 |
| 7 | 3 | 37 |

Suppose p ≥ 2048 is prime, the step at p² is one and
a(p²) = X((X−1)H+1) where X = a(p). Every row with H ≤ c
forces a decrease strictly before p². In particular H ≤ 37 forces
all four chains. See [ActualHigh](A211384Track22ActualHigh.lean)
for the statement on the original sequence. No factorization
hypothesis on X or a(p²) is needed.

For a fall through a threshold C consider its last crossing at i,
where Q_p(i−1) ≥ C and all values from i to y are below C.
[ActualWindow](A211384Track22ActualWindow.lean) bounds y−i by
the spacing of earlier multiples at a first decrease. On scanning
backward from y, cap the running maximum at U. If it increases
by δ to C on including i−1, i ≥ 3, then

    δ a(i) + a(p) ≤ C(a(i)−a(i−1)).

When no earlier bad step exists one can also replace a(p) by
the cost of rounding forward from C a(i−1) at each of the p scaled
steps, requiring increments at least two on eligible composites.
[ActualLift](A211384Track22ActualLift.lean) sums the increases
without counting a given step twice.

For a prime p ≥ 7 with a(p²) = a(p)² and no earlier bad index,
[ActualLimits](A211384Track22ActualLimits.lean) gives
4Q_(3u)(4u) < 3Q_(3u)(4) whenever p < 4u and 12u² < p².
For a first return j to a(jp) = a(j)a(p) as in FirstReturn,
[ActualReach](A211384Track22ActualReach.lean) and
[ActualFall](A211384Track22ActualFall.lean) give a proper divisor
z ≥ 4 with z² ≤ 3j such that for v = j/z and every s with sz < p
one has Q_v((p−s)z) < Q_v(z). These comparisons still need a
descent from a quotient decrease to a composite unit step.

After FinitePowerProductUnit and the core modules, run

```sh
for suffix in Scale Window Pair Level Power Barrier Lift Fall Reach Pace Limits Contact Path Center Reduce Align Spike Close Tight Row Greedy Next High
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A composite crossing forced by a small product

Let C = 495654760199175120533965127. For 2048 ≤ x ≤ y with
a(xy) ≤ C a(x) a(y), there are j ≥ 12 and a composite t with

    2^(j−1) < t < 2^j,     2^(j+1) ≤ xy,
    Q₂(t−1) > R₂(j) ≥ Q₂(s)  for every t ≤ s ≤ 2^j,
    R₂(j) < R₂(j−1),       R₂(j)² < a(t) ≤ R₂(j) M(t),
    C M(t) > 200000^(j−5),   M(t) > 25824426653.

If t is a product of two primes then **its smaller prime is 2, 3,
5 or 7**. The jump at t is strictly larger than one. In particular
a prime-square unit step at p² with p ≥ 2048 and H ≤ C gives all
these conditions with 2t < p². See [ActualEdge](A211384Track22ActualEdge.lean).
The statement does not assume a minimal counterexample or rule out
the simultaneous conditions.

Write W(k) = C a(2^k). Up to a first failure at j of

    W(k) ≤ R₂(k)^(k−3),    k ≥ 11,

the quantities W(k)^(1/(k−3)) are nondecreasing.
[ActualMirror](A211384Track22ActualMirror.lean) finds that failure
by comparing the ratios after ⌊log₂ y⌋ with the earlier ones.
[ActualFloor](A211384Track22ActualFloor.lean) takes the last
crossing of R₂(j)+1. It is strictly before 2^j by greedy rounding at
that power. This gives W(j) ≤ R₂(j)² C M(t).
For p ≤ q with pq=t and p ≥ 1024, the two exponents
k=1+⌊log₂ p⌋, l=1+⌊log₂ q⌋ have k+l ≤ j+1. Comparing W(k) and
W(l) with W(j) gives a(p)a(q) < M(t), impossible for two primes.
[ActualTarget](A211384Track22ActualTarget.lean) uses the same
argument for one large factor and bounds the smaller one by a
power of 200000. [ActualTop](A211384Track22ActualTop.lean)
handles the final eight ranges with j ≤ 15 by the certified table.

Two independent variants work at any base. With l=⌊log_b x⌋ and
r=⌊log_b y⌋, l ≥ 2, the small product condition with coefficient c
gives R_b(j)^(l−1) < c a(x) for some r < j < l+r.
[ActualPeak](A211384Track22ActualPeak.lean) compares this with
the maximum U of R_b(k) over i ≤ k ≤ l, 2 ≤ i ≤ l. If
c a(b^i) ≤ U^(i−2) then a later ratio falls below U.
[ActualMeet](A211384Track22ActualMeet.lean) gives a composite
crossing for i ≥ 3, c a(b^i) ≤ R_b(i)^(i−2), c ≤ a(b^i)^(i−3).

After ActualHigh and the core modules, run

```sh
for suffix in Flat Late Peak Short Long Force Meet Test Mirror Floor Budget Loss Target Rise Block End Top Link Edge
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Controlling the jump at a doubling crossing

Suppose x,y ≥ 257 and a(xy) ≤ 2^56 a(x) a(y). There are r,t with
1664 < t ≤ r, r+1 < 2t and 2r < xy such that t is composite and

    Q₂(t−1) > Q₂(t),    a(t)−a(t−1) > 2^45,    M(t) > 2^46.

If t is a product of two primes, **the smaller prime is 2 or 3**.
More generally, for 5 ≤ p ≤ q and pq ≤ r, both M(t) and twice
the jump at t are strictly larger than a(p)a(q).
See [ActualSeed](A211384Track22ActualSeed.lean) and
[ActualInside](A211384Track22ActualInside.lean). These conclusions
apply to a unit step at p², p prime ≥ 257, with H ≤ 2^56. The
crossing is itself a large jump. Finding an earlier composite unit
step remains open.

Take E(0),…,E(3) = 9,11,13,16 and E(k+4) = 2 E(k). Write
D(x) = min { k | x ≤ E(k) } and W(x) = 2^35 a(x). Among indices
from 257 through xy let r be the first maximizing W(r)^(1/D(r)).
Write F for that maximum. Lean uses only integer powers.
The verified table gives F > 8 and r > 3328. If 2r ≥ xy then
D(x)+D(y)+11 ≤ D(xy) ≤ D(r)+4 gives

    W(r) ≤ W(xy) ≤ 8^7 W(x) W(y) < F^D(r),

a contradiction. Compare Q₂ at ⌈r/2⌉ and r with F^4. The first
strictly exceeds F^4 by minimality of r, the second is at most
F^4. Take t one after the last exceedance. Greedy rounding gives

    a(t) ≤ Q₂(t) min(M(t), 2(a(t)−a(t−1))).

Since a(r) ≤ a(2t), the minimum multiplied by 2^35 is at least
F^(D(r)−8). [ActualPay](A211384Track22ActualPay.lean) verifies
D(pq) ≥ D(q)+8+k with a(p) ≤ 8^k for 5 ≤ p ≤ 256, q ≥ 257
and a suitable positive k. For p,q ≥ 257 the product inequality
on D suffices, while both small factors are covered by a(256)².

After ActualEdge and the core modules, run

```sh
for suffix in Rank Degree Compare Record Band Separation Maximal Reachable Pay Inside Seed
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### First failure of the comparison at arbitrary integer indices

If a prime quotient decreases below N, there are n < N, z > 1 and x,y
with

    2z ≤ x < 4z,     3z ≤ y < 9z,     n = ⌊xy/z⌋,     6z ≤ n < 36z,
    a(x)a(y) > a(n)a(z).

[ActualWhole](A211384Track22ActualWhole.lean) takes the least possible
n, then the largest z, with the lower bounds on x and y. For x ≥ 4z,
compare a(2z)a(y) with a(2y)a(z). One choice gives a smaller n and the
other replaces z by 2z. The analogous split uses 3z when y ≥ 9z.
If the chosen x and y have the form pz,qz with ordered primes p ≤ q,
then only (2,3), (2,5), (2,7) and (3,3) are possible. The construction
does **not** ensure this form. In particular these restrictions do not
apply directly to a first failure among prime comparisons alone.

For x = 2z and y > 3z, n = 2y. Put D = Q₂(z)−Q₂(y) > 0 and
J = a(y)−a(y−1). Then Q₂(y−1) ≥ Q₂(z) and

    D a(y) a(z) < J a(2z),      D a(z) < J ≤ M(y),
    D a(z)² < M(y) a(b)         for 2z ≤ 3b and 1 < b ≤ z.

The first estimate uses the integer cost of the drop. The last uses
Q₃(b) ≤ Q₃(2z) and a(6z) ≤ a(n). See
[ActualUniversal](A211384Track22ActualUniversal.lean).
If y = pq with primes p,q and q ≥ 540, either p is 2 or 3 or else
p is 5 or 7, y < 4z and

    Q₂(q) ≤ Q₂(y),     0 < D < a(p) ≤ 13.

In the latter case a(4q) ≥ 24 a(2q) gives Q₂(q)M(y) ≤ a(y).
See [ActualProduct](A211384Track22ActualProduct.lean) and
[ActualDisplace](A211384Track22ActualDisplace.lean).

At x = y = 3z the drop Q₃(z)−Q₃(3z) is strictly between 0 and
K = M(3z)/a(z). This rules out every z = 3^k. When Q₃(z) ≥ K(K+1)
the drop Q₃(3z−1)−Q₃(3z) is at most K. For prime z ≥ 150
the two bounds are 3 and 4 respectively. See
[ActualUsual](A211384Track22ActualUsual.lean).
A proof that a failed comparison implies a composite unit step
before N is still needed.

After ActualSeed and the core modules, run

```sh
for suffix in Initial Advance Whole Log Shorter Cutoff Proper Product Constraint Universal Displace Small Usual
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Estimates on both sides of a first ternary decrease

At a first failure with x = y = 3z, write U = Q₃(z),
D = U−Q₃(3z), K = M(3z)/a(z), W = a(9z)−a(9z−3).
Then

    W + D a(3z) ≤ U (a(3z)−a(3z−1)),     W ≤ (K−D)a(3z).
    a(3z−j) a(3z+j) < a(3z) (a(3z)−D a(z))     for 1 ≤ j ≤ z.

For the second estimate on products, compare at 9z−1 using
(3z−j)(3z+j) < 9z². In particular K² ≤ U implies
a(3z+1)−a(3z) < M(3z). See [ActualCeiling](A211384Track22ActualCeiling.lean)
and [ActualPrime](A211384Track22ActualPrime.lean).

For every b with z < b < 3z/2 we have Q₂(b) < Q₂(3b)
and Q₂(b) ≤ Q₂(3b+1), with equality in the latter requiring
a(3b+1)−a(3b) > a(b). If 2b+1 = 3z, put S(t) = a(2t)−a(2t−2).
Then S(3b+1) + D a(3z) < U S(b+1). When the doubling quotient
stays constant from b to b+1 and from 3b to 3b+1 this gives

    a(3b+1)−a(3b) < Q₃(b) (a(b+1)−a(b)).

See [ActualThree](A211384Track22ActualThree.lean) and
[ActualUse](A211384Track22ActualUse.lean).

[ActualCover](A211384Track22ActualCover.lean) gives a direct descent
test. For a composite t ≥ 26 put B = a(pt)−a(p(t−1)) with p > 0.
If B ≤ a(t−1), Qₚ(t) M(t) < a(t−1)+B and B < 2 Qₚ(t), then t
gives a unit step. The first two inequalities force Qₚ(t−1) = Qₚ(t).
The interval estimates above do not yet force these conditions.

After ActualUsual and the core modules, run

```sh
for suffix in Ceiling Enough Prime Cover Three Use
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two required multiples strictly between neighboring products

Let p be an odd prime, 1 < t < p, p+1 < 2t, X = a(p), U = a(t−1),
V = a(t). Suppose a(p²) = X², gcd(U,X) = 1 and (X−V) gcd(V,X) ≤ V.
Put L = lcm(V,X−1), H = lcm(U,a(p+1)). Then

    (⌊UX/L⌋ + 1)L < ⌊(VX−1)/H⌋ H.

Indeed the indices (t−1)p, t(p−1), (t−1)(p+1), tp occur in this
order. Their outside terms bound the inside terms strictly between UX
and VX. The inside terms are multiples of L and H respectively.
See [ActualWindowCap](A211384Track22ActualWindowCap.lean), including
a version that charges the distances between the four indices.

There is also a direct descent test. Assume 26 ≤ t, t+1 < p and t
composite. Keep the exact square, the ordering and gcd(U,X) = 1.
Write d = X−U, J = V−U. If (d J)² ≤ U then **t gives a unit step**.
The inner multiples have the forms V(X−k) and U(X+i), with
1 ≤ k,i ≤ J. Reduction modulo X−1 gives (X−1) | (d−J−1)(k−1).
Also a(p+1) divides X²−1 and U(X+i), hence divides (d²−1)(i²−1).
The bounds give k = i = 1 and the order of the multiples forces J = 1.
One may replace J by M(t) in the size condition.
See [ActualFloorCap](A211384Track22ActualFloorCap.lean).

For any exact square, with no coprimality condition,
Qᵢ(p−1) ≤ Qᵢ(p) < Qᵢ₊₁(p−1) for 1 ≤ i < p−1.
For vd = p−1 and j dividing p+1 the factor

    Qⱼ(d)/gcd(Qⱼ(d),Qᵥ(d))

divides X+1. Thus its gcd with X−1 divides two. For j = 2, v > 2
this only tests terms strictly below p.
See [ActualLarge](A211384Track22ActualLarge.lean)
and [ActualFinal](A211384Track22ActualFinal.lean).

Running `python3 window211384.py 1000000` gives 78,473 primes from
101 through one million. The window inequality excludes 78,430,
the residue X ≡ 1 modulo 54 excludes four more and the test at j = 2
excludes the last 39. This is a numerical comparison of the tests
inside a previously covered range. It does not extend the certified
range or eliminate arbitrary prime-square unit steps.

After ActualUse and the core modules, run

```sh
for suffix in Direct Full Stretch Exit FloorCap RatioCap WindowCap Large Final
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Both predecessor quotients at the first comparison on scale six

Assume FirstTilt n z (2z) (3z), so n = 6z. Put X = a(z), U = Q₂(z),
V = Q₃(z), R = Q₂(3z−1), d = U−Q₂(3z), e = V−Q₃(2z).
Both d,e are positive and dV = eU. For every b with 1 < b < z,

    Q₂(b) ≤ min(Q₂(3z−2), R),    Q₃(b) ≤ Q₃(2z−1).

If R ≥ U then e < K₃(z). If Q₃(2z−1) ≥ V then d < K₂(z).
Here Kᵢ(z) = M(iz)/X. See [ActualSix](A211384Track22ActualSix.lean)
and [ActualSixLoss](A211384Track22ActualSixLoss.lean).

Suppose now z is prime, z ≥ 150 and R ≥ U. Then X is odd and

    (d,e) ∈ {(1,2), (1,3), (2,3)},    R ∈ {U,U+1}.

For 1 < b < z with 2z ≤ 3b we have
(U−3)X < (V−e)a(b). In particular 7X < 23a(b), strengthened
to 21X < 46a(b) for V = 2U and 7X < 11a(b) for 2V = 3U.
See [ActualSixGrid](A211384Track22ActualSixGrid.lean),
[ActualSixEnd](A211384Track22ActualSixEnd.lean) and
[ActualSixForce](A211384Track22ActualSixForce.lean).

For **R = U+1** only (d,e) = (1,2) is possible. Write Y = X−1.
The integer r = a(3z−1)+4X−a(3z) satisfies

    r ≡ 4 mod 6,    a(n)−a(n−2)+(U+1)r = 4X,    U+1 < X.

Indeed 4 divides 6z−2, so a(6z−2) is even. Since U is even,
a(3z−1) must also be even. The factor three at 3z−1 supplies
the other residue. See [ActualSixFlat](A211384Track22ActualSixFlat.lean).

The rise V−Q₃(z−1) is at least three. Equality implies r = 4,
12 divides Y, U+6 ≤ Y ≤ 2U−12 and

    a(3z−1)−a(3z−3) = 2U−Y,    a(n)−a(n−2) = 4(Y−U).

In this case either the earlier comparison at 6(z−1) is an
equality in both quotients or 2z−1 is composite with jump at
least U−3. The proof uses the short interval to order the doubling
quotients and divisibility to cancel the two possible small differences.
If 2z−1 and 3z−2 are both prime, Q₂(z−1) = U−1 and
a(n−3)−a(n−4) = a(2z). See
[ActualSixSmall](A211384Track22ActualSixSmall.lean),
[ActualSixRange](A211384Track22ActualSixRange.lean) and
[ActualSixCost](A211384Track22ActualSixCost.lean).
Neither an equality nor a large jump yet forces a unit step.

After ActualFinal and the core modules, run

```sh
for suffix in Six SixLoss SixBill SixGrid SixEnd SixPrevious SixRise SixFlat SixMod SixForce SixPrime SixSmall SixBand SixRange SixNear SixPair SixCost
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Final crossings of all intermediate quotient levels

First, in the scale-six case with z prime, z ≥ 150 and R > U as above,
[ActualSixMove](A211384Track22ActualSixMove.lean) proves U+6 ≤ a(z−1).
If also Q₃(2z−1) > V then 2z−1 cannot be prime.

Return to a Peak p q z, with p < q and q ≥ 5. For **every** integer c
with Qₚ(qz) < c ≤ Qₚ(z), take the last i ≤ qz where the quotient
crosses from at least c to below c. Then i > (q−2)z, or i > (q−1)z
for odd p. Put J(i) = a(i)−a(i−1). If puz ≤ i and u is positive,
with u odd when p = 2, then

    J(i) > a(uz),    J(i) > Q₂(puz)a(uz) if 2puz ≤ i.

The first inequality also holds with a(⌊i/k⌋) on the right, for k = 7
when p = 2 and k = 2p otherwise. Thus for fixed p and sufficiently
large qz, any factorization i = rs into primes r ≤ s has r < 16k.
For q ≥ 2(2p+1)² and z sufficiently large in terms of p, we get
r ≤ 2p by applying the second inequality. See
[ActualShiftCost](A211384Track22ActualShiftCost.lean) through
[ActualShiftBox](A211384Track22ActualShiftBox.lean).

For fixed p, prime z, q ≥ 2p and sufficiently large pqz we also have
Qₚ(qz−1) ≤ Qₚ(qz), so i < qz. Indeed a(pz)a(q) < a(qz) gives
Qₚ(z)M(qz) ≤ a(qz), precluding the endpoint drop. The endpoint
conclusion holds explicitly for p = 2, q ≥ 5, z ≥ 313, and for
p = 3, q ≥ 7, z ≥ 175. See
[ActualShiftThreshold](A211384Track22ActualShiftThreshold.lean) through
[ActualShiftPair](A211384Track22ActualShiftPair.lean).

Finally, for q ≥ 31 and qz ≥ 420000, without requiring z prime,
[ActualShiftMain](A211384Track22ActualShiftMain.lean) gives

* p = 2 implies J(i) > a(⌊5i/12⌋) and r ∈ {2,3} if i = rs.
* p = 3 implies J(i) > a(⌊3i/10⌋) and r ∈ {2,3,5} if i = rs.

These are necessary conditions on a first quotient loss. They do
not preclude crossings at indices with three or more prime factors.

After ActualSixCost and the core modules, run

```sh
for suffix in SixMove ShiftCost ShiftInterval ShiftInterior ShiftLate ShiftPrime ShiftBox ShiftThreshold ShiftFour ShiftFixed ShiftPair ShiftMain
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Large composite drops at distinct divisors

At a Peak p q z with largest base among all peaks at the same product,
let U = Qₚ(z). If d divides z, d < q, and p or d is odd, then

    Qₚ(qz/d) < U.

For d > 1 delete one prime of d, using largest-base strictness in
[WideChoice](A211384Track22WideChoice.lean), then project to the
remaining divisor. When (p+2)d ≤ q there is a composite j with

    z < j ≤ qz/d < j + t z,    Qₚ(j) < U ≤ Qₚ(j−1),
    a(z) < a(j)−a(j−1) ≤ M(j),

where t = 2 for p = 2 and t = 1 otherwise. The quotient stays below U
from j through qz/d inclusive. The j are distinct for every pair of
eligible divisors with product ≤ q. Thus **the number of such drops
is at least the number of eligible d with d² ≤ q**. This also works
for even z and p = 2, counting odd d. See
[ActualShiftDrop](A211384Track22ActualShiftDrop.lean) and
[ActualShiftOne](A211384Track22ActualShiftOne.lean).

When q > z and p or z is odd, distinctness holds for all eligible d.
The endpoints qx at x = z/d differ by at least tq, since x is odd
in the binary case. For q ≥ (p+2)z this gives at least as many drops
as divisors of z. See [ActualShiftLevel](A211384Track22ActualShiftLevel.lean)
and [ActualShiftOdd](A211384Track22ActualShiftOdd.lean).

Without largest-base maximality, let Qₚ(qz) < c ≤ U. At prime z
the following earlier composite crossings of c have jump > a(z).

* For p = 3, q ≥ 11 and z ≥ 175, one occurs at j with
  2j < qz ≤ 2(j+z).
* For p = 2, q ≥ 13, z ≥ 313 and 3 dividing qz−1, one occurs
  at j with 3j < qz ≤ 3(j+2z).

See [ActualShiftRepeat](A211384Track22ActualShiftRepeat.lean).
For p = 2, q ≥ 13 and prime z ≥ 313, suppose no such crossing of c
occurs through ⌊(qz−1)/2⌋. Then qz = 2s+1, 3 divides 2s−1,
Q₂(2s) ≤ Q₂(qz) < c ≤ min(Q₂(2s−1),Q₂(s),Q₂(s−1)), and

    c−Q₂(2s) < K₂(s),    (c−Q₂(2s)) Q₂(s) < c K₂(s).

Here K₂(s) = M(2s)/a(s). Every odd divisor v > 1 of 2s leaves
2s/v < 4z. For q > 8z this forces s = r 2ᵏ for one odd prime r,
2ᵏ < 2z, and K₂(s) divides the numerator of Q₂(2ᵏ)/Qᵣ(2ᵏ) in
lowest terms. In this range the jump at 2s exceeds a(z) and another
jump exceeds a(z) either at s or at a strict doubling quotient drop
in (s,2s). See [ActualShiftRoutes](A211384Track22ActualShiftRoutes.lean)
through [ActualShiftChain](A211384Track22ActualShiftChain.lean).

The large drops cannot be the smaller unit step needed for descent.
A proof that they force a unit step at another index is still missing.

After ActualShiftMain and the core modules, run

```sh
for suffix in ShiftReplay ShiftClose ShiftFall ShiftSmall ShiftRepeat ShiftRoutes ShiftRoots ShiftJump ShiftFloor ShiftChain ShiftPrimeCost ShiftLevel ShiftOdd ShiftDrop ShiftOne
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Recovering the lost levels before the next odd multiple

At a Peak p q z let U = Qₚ(z), N = pqz. For every x with 0 < x,
x + 2z ≤ qz and Qₚ(x) < U there is an odd multiple uz strictly between
x and x + 2z with Qₚ(uz) ≥ U. Every level b with Qₚ(x) ≤ b < U
therefore has a recovery Qₚ(i−1) ≤ b < Qₚ(i) in (x,uz].
For p = 2, z prime ≥ 5, q ≥ 2z and a largest-base Peak we may
take x = q. Then Q₂(q−1) ≤ Q₂(q) ≤ U−3 and 3 divides both Q₂(q)
and U. See [ActualRecoverLeft](A211384Track22ActualRecoverLeft.lean).

At i ≥ 3 let A = Qₚ(i−1), K = M(pi)/a(i), F = a(pi−1)−a(p(i−1))
and J = a(i)−a(i−1). If K divides a recovered level b, then

    (b−A) a(i−1) + b J ≤ F.

Indeed the preceding multiple b a(i) cannot exceed a(pi−1).
If i is composite with 26 ≤ i < N, replacing J by 2 and violating
this inequality gives a smaller counterexample at i.
For p = 2, b > A forces 2i−1 to have at least two distinct prime
factors. Under Prior N with 196000 ≤ i < N, if 2i−1 = rs for
primes r ≤ s then r = 3 and a(i) < 4a(s). See
[ActualRecoverGrid](A211384Track22ActualRecoverGrid.lean) through
[ActualRecoverPrime](A211384Track22ActualRecoverPrime.lean).

Suppose there is no earlier counterexample. Let e = 2 at composites
in [26,N) and 1 elsewhere. Put

    B = A + K + ⌊max(0,F−Ae)/a(i)⌋ − [F < Ae],
    C(i) = max(0,K⌊B/K⌋−A),     D(i) = max(0,A−Qₚ(i)).

Then Qₚ(i) + D(i) ≤ A + C(i). In particular a rise is impossible
if K divides A and F < Ae. Summing for x ≥ 2 gives

    U + ∑ D(i) ≤ Qₚ(x) + ∑ C(i)    over x < i ≤ uz.

For q ≥ 2z, a largest-base Peak and p or z odd, a violation at
x = qd for **any** proper divisor d of z, at every multiple of z
in (x,x+2z), gives a smaller counterexample. There are at most two
such multiples. See [ActualRecoverLimit](A211384Track22ActualRecoverLimit.lean)
through [ActualRecoverLevels](A211384Track22ActualRecoverLevels.lean).
There is no proof that any interval must violate the bound.

After ActualShiftOne and the core modules, run

```sh
for suffix in RecoverGrid RecoverStart RecoverPrime RecoverLeft RecoverLimit RecoverJoint RecoverDivisor RecoverLevels
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two earlier tests at the first failure with scales two and three

Assume FirstTilt n z (2z) (3z) with prime z ≥ 150. Put U = Q₂(z),
Y = a(z−1). In the case Q₂(3z−1) > U and Q₃(z−1)+3 = Q₃(z),
let r = (z−1)/2, s = (3z−1)/2, A = Q₂(r), B = Q₂(s−1), C = Q₂(s),
W = a(s−1), J = a(s)−W and T = a(2s)−a(2s−2). Then

    T = 2U−Y,     12 | T,     12 ≤ T ≤ Y−12,
    C ≤ B,        (B−C)W+T = CJ,     3B < U.

In particular **J = 1 iff C = B and B+Y = 2U**. At composite s,
if (B−1)M(s) < W+T, either T < 2B or B not dividing T suffices for
descent. In the flat case C = B one has 2YJ < W and
B(W−YJ) = Y(Y−3). See [SixHalfStep](A211384Track22ActualSixHalfStep.lean)
through [SixHalfCarry](A211384Track22ActualSixHalfCarry.lean).

At the earlier base r we have A ≤ B, B Q₃(r) = A(2U−3) and 6A < Q₃(r).
Thus every power of two dividing B divides A, even if C < B.
If C = B then B/gcd(B,A) divides Y−3. If s is prime then 4 divides A,
16 divides Y and 12 divides B. See
[SixHalfLevel](A211384Track22ActualSixHalfLevel.lean) and
[SixHalfBound](A211384Track22ActualSixHalfBound.lean).

For prime s the pitch M(4s)/a(2s) divides both 2 and the odd number
U+1. Hence U a(3z−1) ≤ a(n−3) by greedy rounding. Assume in addition
that 2z−1 is prime. Then Q₂(z−1) = U−1 with **no primality
assumption on t = 3z−2**. Write G = a(n−3)−a(n−4). Then

    G + U(a(t)−a(t−1)) = U(Y+2) + (U−Q₂(t))a(t).

If Q₂(t) = U−1, the jump at t is divisible by three and G > a(t)+2U.
Otherwise Q₂(t) = U and G ≤ a(2z) < a(t). The step at t is one
exactly when G = a(2z). At composite t the interval
UY < G ≤ a(t)+2U forces a smaller counterexample. See
[SixHalfPrice](A211384Track22ActualSixHalfPrice.lean) through
[SixHalfFirst](A211384Track22ActualSixHalfFirst.lean). No proof forces
either descent test at a general quotient decrease.

After ActualRecoverLevels and the core modules, run

```sh
for suffix in SixHalf SixHalfStep SixHalfFlat SixHalfDrop SixHalfPrime SixHalfFactor SixHalfWidth SixHalfCarry SixHalfExtra SixHalfLevel SixHalfBound SixHalfPrice SixHalfLast SixHalfEarlier SixHalfShort SixHalfRule SixHalfFirst
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Testing earlier increments with one fixed divisor

For arbitrary p,b > 0 and b ≤ x ≤ y suppose

    Qₚ(y)(a(y)−a(b)) < a(b).

Write A(x) and R(x) for the quotient and remainder of a(px) on division
by a(b). Then A(x) = Qₚ(x), R(x) = A(x)(a(x)−a(b)) and
E(x) = ⌊R(x)/A(x)⌋ = a(x)−a(b). In particular, a composite
x ∈ [26,n) with b < x and E(x) ≤ E(x−1)+1 gives a smaller
counterexample. If there is none, let e(x) = 2 on composites in
[26,n) and 1 elsewhere. The nondecreasing quotients give

    R(y) ≥ ∑ [A(x)e(x) + (A(x)−A(x−1))E(x−1)]   over b < x ≤ y.

See [NeighborRange](A211384Track22ActualNeighborRange.lean) through
[NeighborRepeat](A211384Track22ActualNeighborRepeat.lean).
The bound is necessary. Its failure has not been deduced from a
general decrease.

Return to FirstTilt n z (2z) (3z) with prime z ≥ 150, U = Q₂(z),
Y = a(z−1), Q₂(3z−1) > U and Q₃(z−1)+3 = Q₃(z). Put t = 3z−2,
G = a(n−3)−a(n−4), D = a(n−2)−a(n−4) and W = a(t−1).
The previous descent interval **no longer requires a prime midpoint**.
If 2z−1 is prime and UY < G ≤ a(t)+2U then Q₂(z−1) = U−1,
Q₂(t) = U, G = a(2z) and the step at t is one.
See [SixHalfLower](A211384Track22ActualSixHalfLower.lean).

Even if 2z−1 is composite, we have

    Q₂(t) = U+1−⌊D/W⌋,
    a(t) = W+1   iff   (U+1)(2U−Y) < D mod W + 2(U+1−⌊D/W⌋).

This follows by taking b = t−1, y = t+1 in the short interval.
The right hand side uses no term at t. See
[NeighborTest](A211384Track22ActualNeighborTest.lean).

Alternatively let B = Q₂(t), C = Q₃(2z−1) and g = gcd(C,B).
Then 2U−3 ≤ C ≤ 2U+4. For g ≤ 2 the condition C | G+B(W+1)
is equivalent to a unit step at t. In general it suffices that
g(2U−Y−1) ≤ 2U−3. For prime (3z−1)/2 and z ≥ 225, g ≤ 10
suffices, as holds whenever U ≤ B+3 and C ≠ 2B. See
[NeighborOrder](A211384Track22ActualNeighborOrder.lean) through
[NeighborTurn](A211384Track22ActualNeighborTurn.lean).
[NeighborTotal](A211384Track22ActualNeighborTotal.lean) gives a
two-residue test without a restriction on g, using the coprime
quotients U+1 and U−1. These tests do not show that t must be
composite or that either divisibility condition always holds.

After ActualSixHalfFirst and the core modules, run

```sh
for suffix in SixHalfTerm SixHalfChain SixHalfClose SixHalfLower NeighborBalance NeighborDescent NeighborRise NeighborOrder NeighborDrop NeighborTurn NeighborTurnCost NeighborTotal NeighborSmall NeighborEqual NeighborTest NeighborRange NeighborCase NeighborRepeat
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A fixed upper crossing for each recovered level

At a Peak p q z write N = pqz, U = Qₚ(z). For 2 ≤ x, x+2z ≤ qz and
Qₚ(x) ≤ b < U there is a **unique** w with 0 < w < 2z such that

    a(p(x+w−1)) < (b+1)a(x) ≤ a(p(x+w)).

The existence follows from recovery before the next odd multiple of z.
If Qₚ(x+2z)(a(x+2z)−a(x)) < a(x), this w also locates the quotient
crossing. A violation of the short interval remainder bound at that
single w gives an earlier counterexample, by
[NeighborFull](A211384Track22ActualNeighborFull.lean).

Without any short interval or prime-gap hypothesis let M(i) be
the greedy modulus, e(i) = 2 at composite i in [26,N) and 1 elsewhere.
Write L and E for the sums of M and e over x < i ≤ x+w, respectively.
If there is no earlier counterexample, either

    a(x) ≤ bL

or both of the following hold, with t = p(x+w−1),

    (b+1)(a(x)+E) ≤ a(t+p),      (b+1)E < ∑ M(i)   over t < i ≤ t+p.

Indeed a(x)+E ≤ a(x+w) ≤ a(x)+L. If a(x) > bL then
b a(x+w) < (b+1)a(x) ≤ a(t+p). Divisibility at t+p forces the
next multiple of a(x+w). The strict bound on the last p moduli
then follows from a(t) < (b+1)a(x).

For a largest-base Peak apply this at x = qz/d and b = U−1 for
**every** divisor d of z with 1 < d, 2d ≤ q and p or d odd.
[NeighborScale](A211384Track22ActualNeighborScale.lean) proves
descent from a(x) > bL and ∑ M(i) ≤ (b+1)E at even one of these
crossings. It remains open whether a crossing must break one of
the necessary bounds. The divisor hypotheses need not cover all choices of p,q,z.

After ActualNeighborRepeat and the core modules, run

```sh
for suffix in NeighborBoth NeighborFull NeighborWidth NeighborBudget NeighborLevel NeighborPrefix NeighborScale
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Using the actual overshoot at the crossing

The upper sum in the preceding test has a limitation. It includes
M(pi) for i = x+w, hence is at least a(i) when p,i > 1. Whenever
a(i) > (b+1)E, the test based on the sum cannot succeed.
[NeighborFinish](A211384Track22ActualNeighborFinish.lean) uses
the actual overshoot instead. At the crossing above,

    bL < a(x),    a(pi)−(b+1)a(x) < (b+1)E

together force an earlier counterexample. The same conclusion
holds at a largest-base Peak with the divisor conditions above and
b = U−1. It remains to force these inequalities simultaneously
or find a different obstruction to recovery.

After ActualNeighborScale and the core modules, run

```sh
for suffix in NeighborFinish
do
  f=A211384Track22Actual$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact quotient and short intervals in the actual overshoot test

Write `J = a(x+w)-a(x)`, `L = accumulated modulus x w`, and
`E = accumulated (fee n) x w`. Define `Miss n p x w b` to mean that
`2 ≤ x`, the scaled path has reached `(b+1)a(x)`, and both
`bL < a(x)` and `a(p(x+w))-(b+1)a(x) < (b+1)E` hold.
The previous descent test gives `Earlier n` from these conditions.

With `2 ≤ x` and `bL < a(x)`, `miss_iff` gives the exact equivalence
to `Q p (x+w) = b+1` and `J < E`. Indeed the greedy upper bound
gives `J ≤ L`, so the quotient is at least `b+1`. An additional quotient
unit would contribute at least `a(x)+(b+2)w > 2(b+1)w` to the overshoot.
Any miss has `1 ≤ w ≤ 30` by two multiples of a common index within a
long interval, together with growth between them.

Suppose also that `Prior n`, `p*x < n` and `Q p x ≤ b`.

* For `4 ≤ p` and `6 ≤ x`, a miss requires `w=1`, an even start,
  and a composite unit step at `x+1` with every prime divisor at least
  `p`. In particular `p*p ≤ x+1`.
* For `3 ≤ p` and `4 ≤ x`, an odd start requires a composite step
  at `x` larger than `b` times the step at `x/2+1`.
* For `2 ≤ p` and prime `x=2r+1 ≥ 5`, a miss requires `p=2`,
  at least two steps and `Q 2 (2*r) ≤ Q 2 x ≤ b < Q 2 r`.
  The repeated-doubling pair falls outside the prior comparisons.

These are restrictions on the recovery method. The existence of a miss
at a first quotient loss remains open.

After ActualNeighborFinish and the core modules, run

```sh
for suffix in Span Long Limit Half Scale Factor Single Third Prime Exact
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Half-index drops and a uniform bound on separated moduli

Let `Below p x w b` mean that the term at `p(x+w−1)` is below
`(b+1)a(x)`. Suppose `Miss n 2 x w b` and `Below 2 x w b`, with
`x=2r+1 ≥ 5` prime. Then

    Q₂(2r) ≤ Q₂(x) ≤ Q₂(2r+2) ≤ b < min(Q₂(r),Q₂(r+1)).

The even-term gap `d = a(2r+2)−a(2r)` is divisible by three and
at most `2w`. If `2w ≤ b`, then `Q₂(r+1) < Q₂(r)` and
`a(r+1) < Q₂(r) M(r+1)`. If also `r+1` is prime, there is a
positive integer t with

    Q₂(r) = t a(r+1) + d,    Q₂(r+1) = t a(r) + d > 3b.

In particular `a(2r) > a(r)²`.

[Force](A211384Track22RecoverForce.lean) applies to **any**
`a(2r) > a(r)²` with `Prior n` and `2^37 ≤ r < n`. Some
`r < j ≤ 2r` has

    2r (a(j)−a(j−1)) > a(r)²

and prime divisors `p < s < u < ps`, with p the least prime
divisor of j. [Trace](A211384Track22RecoverTrace.lean) combines
the two results, locating the large jump strictly before x.

Indeed write `j=pi` and let k count distinct prime divisors
of i other than p. Without such a pair s,u the intervals
`[i/s,pi/s]` have disjoint interiors. The modulus is bounded by
`a(i)` times the product of the corresponding p-quotients.
The table gives `Q₃(980) ≥ 3^16`. Applying this comparison at
multiples of 980 across every gap in the union yields

    (r+1470)^16 ∏ Qₚ(i/s) ≤ (4413 (3p)^k)^16 a(r).

Separation also gives `p^(1+k(k+1)/2) ≤ j ≤ 2r`. For `r ≥ 2^37`
this implies `2 (4413 (3p)^k)^16 ≤ r^15` by induction for k ≥ 9
and a finite check below 9. Consequently `2r M(j) ≤ a(r)²` for all
separated j. This contradicts the large jump. Overlapping contributions
and the existence of a smaller unit step remain unresolved.

After RecoverExact, FiniteOrbitSpanMust, FiniteScaleWidth, FiniteHalfSum and the core modules, run

```sh
for suffix in Adjacent Price Ident Gap Cover Delete Packing Size Cut Force Trace
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact position of the witness and a second descent at the third index

Suppose `Miss n p x w b` with `x=2r+1 ≥ 13` and both x and
r+1 prime. Then `x−1` is 0, 12 or 36 modulo 60. The terms at
multiples of 2,3,4,6,12,15,20, together with the bound `w ≤ 30`,
give `2 ≤ w ≤ 4` by [Twelve](A211384Track22RecoverTwelve.lean).
Writing `A=a(x−1)`, we get

    a(x)=A+1,    a(x+1)=A+3,    a(x+2)=A+4.

Thus x+2 is a composite unit step, divisible by three. For
`x ≥ 26`, [Locate](A211384Track22RecoverLocate.lean) gives
`Earlier (x+3)`. These conclusions use neither Prior nor a bound
on the starting quotient.

At width two, if `26 ≤ x`, `x+2 < n`, x is prime, `3 ∣ x+2`
and `bL < a(x)`, a miss is equivalent to all three conditions

    Qₚ(x+2)=b+1,    M(x+1) ∣ A+3,    M(x+2) ∣ A+4.

For `x−1=2r=3k`, with r+1 and k+1 prime and `x ≥ 73`,
`Q₂(r) ≥ 3`, `Q₃(k) ≥ 4`, the two residues are equivalent to
`a(r+1) ∣ Q₂(r)−3` and `a(k+1) ∣ Q₃(k)−4`. See
[Test](A211384Track22RecoverTest.lean) and [Before](A211384Track22RecoverBefore.lean).

Return to a binary miss with x and r+1 prime, `x ≥ 79`,
`x+2 < n`, `Prior n`, and write `a(r)=cu`, `a(k)=cv`,
`d=a(k+1)−a(k)`. There is a positive t such that

    Q₂(r)=t a(r+1)+3,    Q₂(r+1)=t a(r)+3,    Q₃(k+1)<Q₃(k).
    a(k+1) ∣ (du−2v)² + (t−1)du(du−v).

Indeed `a(k+1)` divides `A+4=t cu(cu+1)+3cu+4`. Multiply by
v² and substitute `cv ≡ −d` to get the nonnegative expression.
If `t(du)² < a(k+1)`, the expression must vanish. Then d=t=1,
`a(r)=2a(k)` and `a(x+2)=4a(k+1)²`. Hence `Earlier x` or k+1
is prime with `Q₃(k+1)=4a(k+1)` and `Q₃(k)=4a(k)+8`.
See [Deep](A211384Track22RecoverDeep.lean). Neither a miss at
a first loss nor the strict size hypothesis is known in general.

After RecoverTrace, InterpShiftTwentyNine and the core modules, run

```sh
for suffix in Residue Clock Twelve Locate Minimal Dual Test Before Square Positive Common Deep
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Summing all even moduli with two distinct odd prime factors

Suppose `Prior n`, `w < n`, `2^17 ≤ ⌊log₂ w⌋`, and `a(2w)/a(w)²`
is a record among indices from 2 through w. Then
[Total](A211384Track22RecoverTotal.lean) gives

    8 ∑ M(2x) ≤ a(2w)

over **all** x ≤ w with exactly two distinct odd prime divisors.
This includes repeated prime factors and internal overlap of the two
intervals. The record hypothesis holds at the least w ≥ 2 with
`a(w)² < a(2w)`. The cutoff on w is large.

Indeed for 1 < i ≤ w the record property gives
`Q₂(i)² a(w) ≤ Q₂(w) a(2i)`. Let `L=2^k` be the first power of two
above ⌊log₂ w⌋. Write r > s for the two odd primes and i = x/r.
Then 5i ≤ w. A doubling record at or below w/32, transported to an odd
multiple between 2i and w/2, gives `(2L)^16 a(2i) ≤ a(w)`.
For `r ≥ 4416(2L)` use the interval estimate at 2i and w instead.
Combining the two cases gives

    (8 L³ r³)² a(2i) ≤ a(w),    8 L³ r³ M(2x) ≤ a(2w).

The second bound uses the record at i and x/s, and
`M(2x) ≤ Q₂(i) Q₂(x/s) a(x)`. See
[Weight](A211384Track22RecoverWeight.lean) and
[Twice](A211384Track22RecoverTwice.lean). For fixed r and s
there are at most L³ choices of x, by its exponents at 2,s,r.
Sum over fewer than r choices of s and use
`∑ 1/r² ≤ 1` over r ≥ 2, proved by telescoping in natural numbers.

At a least quadratic failure in this range,
[Initial](A211384Track22RecoverInitial.lean) forces a jump
at j in (w,2w] with `a(2w) < 2w (a(j)−a(j−1))` and at least
**three distinct odd prime factors**. There are primes p < s < r < ps
dividing j with p its least prime factor. This follows by removing the
entire family above before applying the separated modulus bound.
A jump with more than two odd prime divisors remains possible.

After RecoverDeep, FiniteSquareDilationHeight and the core modules, run

```sh
for suffix in PeakRatio Radius Weight Catalog Twice Ledger Column Total Outside Exception Initial
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Reducing jumps with three prime factors to a shorter interval

Keep the conditions on a first quadratic failure w from
[Initial](A211384Track22RecoverInitial.lean).
[OddChoice](A211384Track22RecoverOddChoice.lean) gives two possibilities.
The jump in (w,2w] has at least four distinct prime factors, or there
is an index 105t in that interval supported on 3, 5 and 7 with

    a(w)² < 2w M(105t).

To see this, write a remaining odd index as psrt with p < s < r < ps.
The other factors of t may repeat these primes. Cancelling two shared
divisors gives

    M(psrt) a(st) a(rt) ≤ a(pst) a(prt) a(srt).

With m = ⌊p/2⌋, compare the first two terms on the right to a(w) a(mrt)
and then a(mrt) a(srt) to a(w) a(rt). The first comparison can use
multipliers 3 and 3 or 2 and 3 except at (3,5,7). As psrt ≤ (st)⁴,
the remaining a(st) covers the full weight 2w.

At 105t take i = ⌈15t/4⌉. Three more product comparisons and the
quadratic bounds at 7t and 14t give
[a necessary inequality](A211384Track22RecoverOddThreshold.lean)

    a(5t)² < (2w)³ a(2i).

The [doubling record at 1473](A211384Track22RecoverOddGrowth.lean)
gives y¹⁹ ≤ 11786¹⁹ a(y) for every positive y < n under Prior n.
In particular 8w⁴ ≤ a(5t). By summing increments,
[OddShift](A211384Track22RecoverOddShift.lean) forces some j with

    5t < j,    4j ≤ 30t+6,    a(5t)² < 8w⁴ (a(j)−a(j−1)).

This last inequality is weaker than a quadratic failure at 5t.

After RecoverInitial, FiniteGreedyOriginThirteenChain, GridLaneSmall and the core modules, run

```sh
for suffix in OddFit OddGrid OddCancel OddSize OddStep OddLast OddProduct OddThreshold OddGrowth OddChoice OddSlice OddShift
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A necessary jump on four or more distinct primes

Assume Prior n and let w < n be the first index above 1 with
a(2w) > a(w)². For ⌊log₂ w⌋ ≥ 2¹⁷,
[InnerFour](A211384Track22RecoverInnerFour.lean) forces indices
y and j satisfying

    w/21 ≤ y ≤ w,    y < j ≤ 2y,
    a(y)² < 8w⁴ (a(j)−a(j−1)),

where j has **at least four distinct prime factors**. Either
y=w and the jump exceeds a(2w)/(2w), or 4j ≤ 6y+6.
[InnerFirst](A211384Track22RecoverInnerFirst.lean) applies this to
the least failure below any given failure.

For the shorter interval from OddShift take y=5t. Write j=px with p
its least prime factor and k the number of other distinct primes.
When the intervals for these primes have disjoint interiors, the
packing bound on k gives

    (3p)^(16k) ≤ (3⁵)¹⁶ p^(8(1+k(k+1)/2)) ≤ (3⁵)¹⁶ (2y)⁸.

This leaves room for the weight 8w⁴. With at most two other primes
and an overlap, write j=psrd with p < s < r < ps. For odd p the
previous comparison works even at (3,5,7), since then 63d ≤ y.
For p=2 and s ≥ 5 use 6rd ≤ y to compare a(2sd) a(2rd) to a(y) a(rd).
In each case M(j) a(sd) ≤ a(y)² and 8w⁴ ≤ a(sd).

At j=30d, 18d ≤ y. Use a(6d)² ≤ a(y) a(2d) and
a(10d) ≤ a(5d)² to obtain M(30d)² a(3d) ≤ a(y)⁴. Now
w ≤ 210(3d) and the nineteenth power lower bound gives
(8w⁴)² ≤ a(3d). This eliminates the remaining triple in the
shorter interval. It does not exclude a jump on four primes.

After RecoverOddShift and the core modules, run

```sh
for suffix in InnerSize InnerApart InnerOdd InnerThirty InnerWeight InnerClose InnerBound InnerFour InnerFirst
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Moving the base of a first failed comparison forward

Let FirstTilt n z x y hold. If b > z, 3b ≤ y and
2b ≤ u ≤ xb/z, then a(u) a(z) < a(x) a(b). The symmetric statement
uses 2b ≤ x and 3b ≤ v ≤ yb/z. These follow by maximality of the
base even when the new product still rounds to n.
See [FrontShift](A211384Track22RecoverFrontShift.lean).

For x=2z and y ≥ 3(z+1), put U=Q₂(z), R=Q₂(y), D=U−R. Then

    Q₂(b) ≤ R < U ≤ Q₂(t)    for z < b ≤ y/3,   3z ≤ t < y.
    D a(z)² < a(2z) M(z+1),   D a(y) a(z) < M(y) a(2z).

Thus the first failure involves two separate drops and a recovery.
When z+1 is prime, D a(z)+3 ≤ R and a(2z)>a(z)². In this case
[FrontFour](A211384Track22RecoverFrontFour.lean) applies the preceding
four-prime result at the first quadratic failure u ≤ z if u meets
the size cutoff. At y ≥ 6z, the whole interval from z+1 through
2z has doubling quotients strictly below U. The tripling analogue
of the two intervals holds at y=3z, x ≥ 2(z+1).

Suppose now x=2z, y=3q and q is prime. For z ≥ 75,
[FrontEight](A211384Track22RecoverFrontEight.lean) gives **3q < 8z**.
Otherwise D a(3z) < 4a(2z) by tripling at q, and D a(4z) < 4a(q)
by doubling at 4z. Since q < 3z, this contradicts 24a(2z) ≤ a(4z).

Write b=⌈2z/3⌉. For z ≥ 6 and q ≥ 2b the sharper conclusions are

    Q₂(q) ≤ R,   U < Q₃(q) ≤ Q₃(2q),   D a(z) < 4a(b),   1 ≤ D ≤ 3.
    4 ∤ a(q).   If a(q) is even, Q₂(3q−1) = U = R+1.

Indeed Q₃(q) ≥ Q₃(b) > U. A modulus at most a(q) would preclude
the drop. When a(q) is even, M(3q) ≤ 2a(q). The cost of the *full*
drop from Q₂(3q−1) then bounds it strictly below two.
See [FrontExact](A211384Track22RecoverFrontExact.lean) and
[FrontParity](A211384Track22RecoverFrontParity.lean). General
composite endpoints and the existence of a unit step remain open.

After RecoverInnerFirst, ActualSmall, ActualSixGrid and the core modules, run

```sh
for suffix in Front FrontStep FrontPrice FrontFour FrontShift FrontDouble FrontThird FrontSlow FrontEight FrontBill FrontExact FrontParity
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact quotient thresholds and a combined bound along a recovery

Put Kᵢ=M(pi)/a(i), Bᵢ=Kᵢ⌊b/Kᵢ⌋, F=a(pi−1)−a(p(i−1)).
For p>1 and i≥3, the greedy recurrence gives

    b < Q_p(i)  ↔  Bᵢ a(i) ≤ a(pi−1).

At a crossing Q_p(i−1) ≤ b < Q_p(i) with i≥4 and no earlier
counterexample below n, let e be the guaranteed fee at i. Then

    (b mod Kᵢ₋₁) a(i−1) + Bᵢ e ≤ (b mod Kᵢ) a(i−1) + F.

If F<a(i−1), F<2Bᵢ and the residue does not increase, the step at
i is a unit and Q_p(i−1)=Bᵢ. This last conclusion needs no exclusion
of earlier counterexamples. See [GateOrder](A211384Track22RecoverGateOrder.lean).

Starting with an upper bound b at i−1, round the smaller of

    Kᵢ (1 + ⌊(Bᵢ₋₁ a(i−1)+F)/(Kᵢ(a(i−1)+e))⌋)
    b + riseCap(n,p,i) − fallSize(p,i)

down to a multiple of Kᵢ at every step. The result bounds the
actual quotient if there is no earlier counterexample. It is at most
the estimate obtained from either method alone. [GatePeak](A211384Track22RecoverGatePeak.lean)
applies this to the mandatory return to a multiple of z after deleting
a divisor at a widest first loss. Showing that all available returns
are too costly in some such interval is still open.

There is also an exact test at the larger scales where the greedy
multiplier at pi exceeds a(i). Here ⌊a(pi−1)/Q_p(i)⌋=a(i)−1.
Taking b=Q_p(i)−1, we get

    a(i)=a(i−1)+1  ↔  a(pi−1)<Bᵢ (a(i−1)+2).

For each prime power i=r^s≥3 there are arbitrarily large scales
p=r^t at which this test works. In fact Q₂(x) is unbounded on
every tail by the finite dilation record estimate. Covering [x,2x]
by two successive intervals between powers of r shows that the
greedy multipliers on powers of r are also unbounded on every tail.

After RecoverFrontParity, FiniteSquareDilationRecord, PrimeOrigin and the core modules, run

```sh
for suffix in Gate GatePair GateOrder GateReach GateEnd GateBoth GateCompare GateRecord GatePowers GateRead GateDetect GatePeak
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Arbitrarily large quotient gains with an exact unit test at any fixed index

For every i>1 and all natural c,d, [PulseRead](A211384Track22RecoverPulseRead.lean)
gives some integer scale p>d satisfying **both**

    c Q_p(i−1) < Q_p(i),     ⌊a(pi−1)/Q_p(i)⌋ = a(i)−1.

This does not require primality or prior quotient comparisons.
[PulseTest](A211384Track22RecoverPulseTest.lean) shows that a(i)=a(i−1)+1
if and only if *every* p>d with the indicated gain satisfies

    a(pi−1) < Q_p(i) (a(i−1)+1).

In particular this test for an earlier counterexample is never vacuous,
even if c and d are large. A single scale satisfying the strict inequality
does not imply a unit step without a bound on the last jump.

Here is the stronger growth statement behind the test. For any fixed
i>1, b>0, C≥0 there are arbitrarily large p with

    C a(p(i−1)) < a(pi),     b (a(pi)−a(pi−1)) < a(pi).

* If the second inequality fails at every sufficiently late multiple,
  the greedy multiplier on that progression is eventually at most b and
  the sequence at these multiples at least doubles every b steps.
* In contrast, a global bound B on those multipliers implies
  a(i^(2t)) ≤ 2^(D i^t) for some constant D. At positive x, every
  multiplier on the progression divides B!. A divisibility induction
  pays one factor of B! per level, at most ⌊log₂ x⌋+1. For x=i^k,
  each remaining divisor j not divisible by i divides gcd(i,j)^k,
  with gcd(i,j)≤i/2. Thus

      a(i^k) ≤ 2^(B! i k) a(⌊i/2⌋^k)^i.

  At large k=2t we have ⌊i/2⌋^k≤i^(k−4), giving the claimed bound
  by induction. This contradicts doubling every b steps.
* The first inequality holds on arbitrarily late blocks of any
  prescribed length. Otherwise overlapping windows cover [x,2x] in
  2i+2 steps with growth at most C per window, contradicting the
  unboundedness of Q₂. If the two inequalities never hold together
  on a tail, take a late block of bC consecutive scales satisfying
  the first. Summing the large last jumps across that block gives
  growth strictly greater than C. The next window contains the
  entire block, forcing the first inequality to continue forever.
  This contradicts the preceding two points.

The proof is in [PulseFind](A211384Track22RecoverPulseFind.lean).
The scales can exceed the original first loss. This still leaves the
problem of forcing a violation on the required finite recovery interval.

After RecoverGatePeak and the core modules, run

```sh
for suffix in Pulse PulseFace PulseDepth PulseUpper PulseCost PulseTail PulseChain PulseMesh PulseFind PulseRead PulseTest
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two large recoveries at the same earlier composite

Suppose FirstTilt n z (2z) y, y>3z, q≤z and M(y)≤b a(q).
Write D=Q₂(z)−Q₂(y)>0. Then

    D a(z) a(y) < b a(q) a(2z).

For q≥150 and b≤24 this forces z<2q and y<4z. For the entire
last drop d=Q₂(y−1)−Q₂(y), we also get

    d a(z) a(y) < b a(q) a(2z) + d b a(q) a(z).

At y=7q with q prime, q≥540, we have 7q/4<z<2q and b=13
is admissible. The intervals (z,2q] and (3q,2z] each contain
a composite j with a jump greater than the term at the right
endpoint divided by three times the interval length. The proof
uses Q₂(q) a(3q) ≤ a(6q). See [NarrowCross](A211384Track22RecoverNarrowCross.lean).

In the first interval we can insist on **simultaneous decreases**
of Q₂ and Q₃. Let S be the sum of jumps at those indices in
(z,t], with z≤t, 2t≤3z, 3t≤y. Put V(i)=a(2i)a(3i).
If at least one quotient does not decrease at i, then
V(i−1)a(i)≤V(i)a(i−1). Therefore

    V(z) a(t) ≤ V(t) (a(z)+S),      V(t) a(2z) ≤ V(z) a(y),
    D a(z) a(t) < b a(q) (a(z)+S).

For t=2q this gives a(2q)<29S. Removing all i with 58a(i)<a(2q)
costs at most a(2q)/58 in the sum. If q≥4419, then
[NarrowReturn](A211384Track22RecoverNarrowReturn.lean) gives a
composite i in (z,2q] where both quotients decrease and

    a(2q) ≤ 58a(i),    a(2q) < 58(2q−z)(a(i)−a(i−1)),
    695 max(Q₂(i), Q₃(i)) < Q₂(z) ≤ min(Q₂(3z), Q₃(2z)).

Here Q₂(q)≥2^19 from the comparison at 1473. Each path must recover
at 6z, where a(6z) is at least Q₂(z)a(3z) rounded **up** to a
multiple of M(6z). [NarrowLast](A211384Track22RecoverNarrowLast.lean)
gives an earlier counterexample if at each such i the smaller
of the two propagated upper bounds on a(6z) misses this threshold.
The argument still permits both recoveries to succeed.

There are also tests on shorter scales. Put
Shrink(u,v,x) for a(⌊vx/u⌋)a(u)<a(v)a(x). At 7q we must have
Shrink(48,84,x) for x=q and x=2z and Shrink(13,22,x) for one of
them. At 5q with the same hypotheses on q we need Shrink(37,58,x)
at one of the two. At 3q with q prime, z≥6 and 2⌈2z/3⌉≤q, we need
Shrink(115,140,⌈2z/3⌉). These are rational comparisons with first
scale below two, outside the hypotheses on FirstTilt.

After RecoverPulseTest and the core modules, run

```sh
for suffix in Narrow NarrowBill NarrowPair NarrowSeeds NarrowGrowth NarrowLate NarrowCross NarrowJoint NarrowSum NarrowMass NarrowLarge NarrowDrops NarrowTop NarrowFactor NarrowReturn NarrowForce NarrowCeiling NarrowLast
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Charging several intervals against the same final block

Suppose FirstTilt n z (2z) y with y > 3z. Write U=Q₂(z), R=Q₂(y),
D=U−R, d=Q₂(y−1)−R and J=a(n)−a(n−1). The entire last drop obeys

    0 < D ≤ d,    d a(z) < a(y)−a(y−1).

Use d a(y−1) < R (a(y)−a(y−1)) and a(y−1) ≥ U a(z).
In particular d < c whenever M(y) ≤ c a(q), q ≤ z.
Thus gcd(Q₂(y),Q₂(t)) < c at both t=z and t=y−1. This also
bounds the gcd of any two divisors obtained from factorizations
of the indices by [GridCommon](A211384Track22RecoverGridCommon.lean).

If y=rq for r in {3,5,7} and q an odd prime, then

    K₂(y) = Q₂(q)/gcd(Q₂(q),Qᵣ(q)).

This uses Q₂(r)=3 dividing Q₂(q) and coprimality with a(r).
At y=7q with q prime ≥ 540, we get 13 ∤ a(q) and d ≤ 12.
Either Q₂(q) ≤ 12 gcd(Q₂(q),Q₇(q)), or R is U rounded down to a
multiple of K₂(y) and the residues of U and Q₂(y−1) modulo K₂(y)
are exactly D and d.

For 1 < b ≤ z, u ≥ 2z, v ≥ 3b and uv < nb,
[GridJoint](A211384Track22RecoverGridJoint.lean) gives

    (a(u)−a(2z))a(v) + (D a(z)+R(a(z)−a(b)))a(y) + J a(b)
      ≤ a(2z)(a(y)−a(v)).

Apply the comparison at n−1 with base b. At y=7q the choice
b=z−k, u=2z+k, v=y−6k works for every 1 ≤ k ≤ q/3. With no
earlier counterexample, [GridSeven](A211384Track22RecoverGridSeven.lean)
bounds the two earlier increments from below by sums of fees
and the final increment from above by the sum of its 6k moduli.
It remains open whether any one of these bounds must fail.

After RecoverNarrowLast and the core modules, run

```sh
for suffix in GridPitch GridSmall GridBill GridResidue GridChoice GridCommon GridSlope GridSlack GridWindow GridBack GridFour GridJoint GridSeven
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Exact quotients just beyond two and three times the base

At FirstTilt n z x y put A=a(z), U=Q₂(z), V=Q₃(z),
B=a(x)−a(2z), C=a(y)−a(3z). If x>2z and B≤A then Q₂(y)=U.
If y>3z and C≤A then Q₃(x)=V. When both apply, a(6z)=UV A
and Q₂(t)=U for every t between 3z and y.

Whenever (UC+VB) A+BC ≤ a(2z) A we have

    Q₂(t)=U for 3z ≤ t and 2t < n,
    Q₃(t)=V for 2z ≤ t and 3t < n.

Indeed a(n)<UV A+a(2z), and any larger quotient would give
at least this value before n. See [RimFull](A211384Track22RecoverRimFull.lean).

Suppose x=2z+1, y=3z+1 and B=C=1, as when both are prime.
Then n=6z+5. Write J=a(3z+2)−a(3z+1). The terms at 6z+2,
6z+3 and 6z+4 exceed UV A by exactly U, V and U(J+1).
The total increase through n is at most U+V, so

    UJ < V < U(J+1),    a(n)−a(n−1) ≤ V mod U.

For z≥6 both quotients strictly increase at z. If D=a(z)−a(z−1),
[RimLast](A211384Track22RecoverRimLast.lean) also gives

    U D ≤ a(2z)−a(2z−1),     V D ≤ a(3z)−a(3z−1)+J.

Compare the factors 2z−1,3z and 2z,3z−1 at base z−1 with
upper indices 6z+3 and 6z+4. Consequently the greedy multipliers
satisfy m(2z)D≤A and m(3z)(D−1)<A.

For 2t=3z we have 3∣U, 4∣V, 3∣J+1 and J<Q₂(t).
If Q₂(t+1)≥Q₂(t), comparing terms at 2t and 2t+2 forces
a(t+1)=a(t)+1 and Q₂(t)=Q₂(t+1)=J+1.
For z≥18 and t+1 composite this gives an earlier counterexample
at t+1, in particular when z is 2 modulo 4.
[RimDrop](A211384Track22RecoverRimDrop.lean) still permits
a strict decrease. The two unit increments and the location of
the failed comparison are also hypotheses here.

After RecoverGridSeven and the core modules, run

```sh
for suffix in RimFlat RimBase RimLock RimLimit RimFull RimUnit RimEdges RimDigit RimBefore RimRise RimLast RimMult RimMod RimHalf RimDrop RimFloor
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Strict earlier growth from the first equality or crossing

Choose the least i>12 with 1<z, 2z≤x, 3z≤y,
xy<(i+1)z and a(i)a(z)≤a(x)a(y), then maximize z.
[FirstSelect](A211384Track22RecoverFirstSelect.lean) supplies such
a contact below any bound where Prior fails. The case at 12 is
the initial equality with (z,x,y)=(2,4,6). The chosen contact has
z>2, x<4z, y<9z. If x>2z then a(x)>a(2z)+a(z), and if y>3z
then a(y)>a(3z)+a(z). This excludes both small increments of the
preceding section at a first contact.

For b>2, p≥2, q≥3 and pqb<i, strict comparison and divisibility give

    Qₚ(b)Q_q(b)a(b) + lcm(a(pb),a(qb)) ≤ a(pqb).

Starting there, scan the greedy recurrence up to i, charging
at least two for each composite index from 26 through i−1.
If some such scan exceeds a(x)a(y)/a(z), there was an earlier
exception. [FirstSweepAny](A211384Track22RecoverFirstSweepAny.lean)
gives a sufficient condition for descent. Existence of an
overshooting scan remains open.

At i=6z put U=Q₂(z), B=Q₂(z−1), D=U−B and R=Q₂(3(z−1)).
Suppose z≥150 is prime, Q₂(3z)<U<Q₂(3z−1) and
Q₃(z)−Q₃(z−1)=3. Then D≥3 and B<R≤U+1. The earlier
quotient identity gives B ∣ (R−B)(2D−3), so U+3≤2D².
For 2(k+3)²<U+3, the jump at 2z−1 must exceed k a(z)
since the next step can add at most 3a(z).

For z≥4419, U≥2¹⁹ gives k=509. A prime power has modulus
at most a(z) there, and any product of two primes has modulus
at most 56a(z) by the earlier comparisons. Both cases are
excluded in [FirstExclude](A211384Track22RecoverFirstExclude.lean).
The restriction to the given quotients and the possibility of
more prime factors remain.

After RecoverRimFloor, RecoverOddGrowth and ActualSixCost and the core modules, run

```sh
for suffix in FirstTie FirstSelect FirstPrior FirstBox FirstExtra FirstTiny FirstMargin FirstPrefix FirstSweep FirstSweepAny FirstCorner FirstStrict FirstDivisor FirstRoot FirstLeap FirstFew FirstExclude
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### The tripling decrease controls the earlier jump multiplier

Keep the prime-base hypotheses in FirstExclude, including z≥4419.
Write U=Q₂(z), B=Q₂(z−1), D=U−B, C=Q₂(3(z−1)),
F=Q₃(z−1)=2U−3, T=Q₃(2z−2) and S=Q₃(2z−1).
[ThirdBand](A211384Track22RecoverThirdBand.lean) gives
2U−2≤S≤2U+4, since (U−3)a(z)≤a(2z−1)
and S a(2z−1)<(2U−2)U a(z).

We have CF=TB and C>B. In particular

    0 < (T−F)−2(C−B),    ((T−F)−2(C−B))F = (T−F)(2D−3).

Combining this with U+3≤2D² and D≥512 gives
U≤(T−F+4)(D−3). The jump at 2z−1 is at least (D−3)a(z).
Thus the greedy multiplier at 2z−1 is at most **max(T−S,0)+11**,
irrespective of the prime factors of 2z−1.

When T≤S, the reduced ratio B/F is one of
1/3, 1/5, 2/5, 1/7, 2/7, 3/7. In particular 7B<6U, so

    8a(2z−2)<7a(2z−1),    8a(6z−6)<7a(6z−3).

This forces a multiplier at most seven at 2z−1 and another at most
22 at one of 6z−5, 6z−4, 6z−3. See
[ThirdEnd](A211384Track22RecoverThirdEnd.lean). Neither these small
multipliers nor a large tripling decrease yet imply a unit step.

After RecoverFirstExclude and the core modules, run

```sh
for suffix in ThirdBand ThirdDigit ThirdChoice ThirdScale ThirdTransfer ThirdBlock ThirdRemainder ThirdLimit ThirdEnd
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A forced earlier fall at prime endpoints

At the first contact choose x,y maximizing a(x)a(y) with the same n,z.
[Optimal](A211384Track22RecoverOptimal.lean) makes this choice possible
whenever Prior fails. Suppose x≤y are primes and x≥3z. Then x<y<4z.
Write 2s=y−1. If s≥25 and there is no earlier exception,

    Q₂(s+1) < Q₂(s) < Q₂(3s) ≤ bothBounds(n,2,s+1,Q₂(s+1),2s−1).

Thus a bound at most Q₂(s) already suffices for descent, by
[OptimalBound](A211384Track22RecoverOptimalBound.lean).
This gives a fixed recovery interval and the exact starting quotient.
It does not yet force that bound or the prime endpoint hypotheses.

Here is how to force the initial fall. Set X=a(x−1), A=a(s),
U=Q₂(s), C=UA and J=a(2s+2)−C. Comparing x−1,y+1 gives

    (J−1)X ≤ C+1,    X≥A+2,    J≤U.

Without a fall, J=U and a(s+1)=A+1. In particular (U−1)X≤C+1.
Take b=⌊s/3⌋. For x≥3z+4 we have z<2b, b<z and
(y−1)²<(n+1)2b. The earlier comparison at 2s gives Q₂(b)<U.
Maximality of z at n therefore requires

    C²a(z) < (X+1)(C+1)Q₂(b)a(b) ≤ (C+U)(C+1)a(b).

Since 3a(b)≤A and a(b)+1≤a(z), the right side is at most C²a(z).
See [OptimalCancel](A211384Track22RecoverOptimalCancel.lean).
Offset one above 3z contradicts the required increment at a free
endpoint, and 3z and 3z+3 are composite. At x=3z+2 the same
argument works when 3 divides s. Otherwise 3 divides s+1, since
y=2s+1 is prime. Then the unit step gives an earlier exception.

For twins y=x+2 there is more. Comparing x+1,y−1 gives
(x+1)²=(n+1)z. One has 3z<x+1<4z, so z cannot be squarefree.
The central term satisfies a(x+1)≥2a(x−1), with equality or a reset
to M(x+1), and 5a(z)<3a(z+1). The strict doubling decrease needs
no exclusion of earlier exceptions or size threshold in this case.
See [OptimalDrop](A211384Track22RecoverOptimalDrop.lean).

After RecoverThirdEnd and RecoverGatePeak and the core modules, run

```sh
for suffix in Optimal OptimalShift OptimalGap OptimalOdd OptimalTwin OptimalUpper OptimalPair OptimalBase OptimalCenter OptimalHalf OptimalExact OptimalFlat OptimalSplit OptimalCancel OptimalDrop OptimalReturn OptimalWider OptimalPath OptimalFit OptimalOffset OptimalLast OptimalBound
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Comparing shifts at a maximizing contact

At BestTie n z x y, let 2z≤i<x, y≤t, it<(n+1)z.
For z<b, 3b≤y and tz≤xb, we get

    (a(t)−a(y))a(z) < (a(x)−a(i))a(b).

Indeed a(i)a(t)≤a(x)a(y) by maximality and
a(t)a(z)<a(x)a(b) by comparison at the larger base b.
See [ScaleWindow](A211384Track22RecoverScaleWindow.lean) for
descent when the lower bound from the step fees reaches this price.

Here is a different test, allowing composite endpoints and
an arbitrary integer scale p. In the same conditions on i,t take
t=p(s+1) and ps≤y. Suppose b<z<pb, 3b≤s, 4a(b)≤a(s)
and (ps)²<(n+1)pb. Then

    Qₚ(b)(a(x)−a(i)) + a(y)−a(ps) ≤ Qₚ(s)

forces Qₚ(s+1)<Qₚ(s). Otherwise the step to p(s+1) and maximality
give Qₚ(b)a(i)≤a(y). The margin
(a(s)+2)(a(s)+1)a(b)≤a(s)²a(z) now contradicts comparison at pb.
See [ScaleInterval](A211384Track22RecoverScaleInterval.lean).

For prime x≤y, y≥3(z+1) and (y+1)z≤x(z+1), use i=x−1, t=y+1,
b=z+1. Thus if y+1≥26 is composite, there is either an earlier
exception or a(z+1)=M(z+1)>2a(z). For twins x,y=x+2 the
reset is compulsory using the residue modulo three alone.

Before a first contact, every i≥300 with a(i)>2a(i−1) has at least
three distinct prime divisors. At i=pqb with p,q distinct primes,
q≥3 and b>1, two-prime support would make M(i)=L(p,q,b),
contradicting strict comparison. Prime powers and products of
two primes are treated separately. See [ScaleMany](A211384Track22RecoverScaleMany.lean).

For twins with z≥299 this applies at z+1, and at x+1 unless
a(x+1)=2a(x−1). Equality gives x≡3 mod 4 and a(x+3)=a(x+1)+3.
If x+1=6b with b>2 supported on two and three, equality is necessary
with multiplier two, gcd(Q₂(b),Q₃(b))=1 and a(x−1)=L(2,3,b).
[ScaleMultiplier](A211384Track22RecoverScaleMultiplier.lean)
does not exclude all such cases.

After RecoverOptimalBound and the core modules, run

```sh
for suffix in ScaleGap ScaleStep ScaleForce ScaleInterval ScaleCeiling ScaleWindow ScaleDouble ScaleTwin ScaleFactors ScaleNormal ScaleCover ScaleThird ScaleMany ScaleCenter ScaleMultiplier
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Costs on both sides of a central half index

At a maximizing twin pair x,x+2 with midpoint x+1=6b, b>2,
suppose 3b has no prime divisor outside two and three. Then

    a(6b−2)=Q₂(b)a(3b),     Q₂(3b)=2Q₂(b),
    Q₂(3b−1)>Q₂(b),         a(6b+2)=a(6b)+3.

Using Q₂(3b+1)<Q₂(3b) and the two exact products gives

    a(b) ≤ a(3b)−a(3b−1),    a(b) < 2(a(3b+1)−a(3b)).

In particular 3b+1 is composite. For b≥4419, neither a product
of two primes nor any prime power is possible there.

Indeed 3b+1 is odd. A divisor five would give 10 dividing 6b+2.
Since gcd(a(6b),a(6b+2)) divides three, the computed terms at 64,
729 and 10 preclude either 64 or 729 dividing 3b. This would force
3b≤32·243. Thus the least prime factor is at least seven.
A prime power now has modulus at most a(b)/2. If 3b+1=pq with
7≤p≤q primes, earlier comparisons and the doubling quotients
at 128 and 192 give 2a(p)a(q)<a(b), also too small for the jump.
See [SmoothFive](A211384Track22RecoverSmoothFive.lean) and
[SmoothPower](A211384Track22RecoverSmoothPower.lean).
More factors and the other midpoint cases remain open.

After RecoverScaleMultiplier and the core modules, run

```sh
for suffix in SmoothTwin SmoothCost SmoothCommon SmoothShort SmoothSemi SmoothSize SmoothFive SmoothPower
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### The exact number of extra multiples at a forced recovery

At a first contact with x=2z one has n=2y. For every z<b with
3b≤y and every 3z≤t<y the doubling quotients satisfy

    Q₂(b) < Q₂(y) ≤ Q₂(z) < Q₂(t).

Both endpoints can be rounded using the allowed multiples of K₂
at their own indices. Write R for the least multiple of K₂(t)
strictly above Q₂(z). In the absence of a smaller counterexample
the rounded start at b must still allow reaching R under both
growth bounds. There is also an exact final constraint.

Step backwards from a(n). At each step subtract the required
increment and round down to a multiple of the preceding modulus.
Let B count all increments and all remainders removed on reaching
2t. There is an integer k≥0 with

    Q₂(y)(a(y)−a(t)) = (R−Q₂(y))a(t) + B + k M(2t),
    R ≤ Q₂(t) ≤ R + k K₂(t).

In fact the forward scan from (R+j K₂(t))a(t) at 2t ends at or below
a(n) exactly when j≤k. The argument works because a forward rounded
step and a backward rounded step impose equivalent inequalities at
positive starting multiples and divisible endpoints. This equivalence
iterates over arbitrary intervals. When the endpoint is unrestricted
it suffices to round it down first. See [RangeTransfer](A211384Track22RecoverRangeTransfer.lean)
and [RangeCapacity](A211384Track22RecoverRangeCapacity.lean).

These are two descriptions of the same constraint. They do not
show that at least one interval violates it.

After RecoverSmoothPower and the core modules, run

```sh
for suffix in RangeTie RangeReturn RangePrice RangeSharp RangeBack RangeResidue RangeMeet RangeBridge RangeExact RangeSlack RangeIdentity RangeDual RangeTransfer RangeCapacity
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A large recovery and a small final loss at three times a prime

Consider a first contact with x=2z, y=3q, q prime, 6≤z and
4z≤3q. Write U=Q₂(z), R=Q₂(3q), S=Q₂(3q−1). Then

    Q₂(q) < R ≤ U < S,    S−R ≤ 3,    U−R ≤ 2.

For a strict loss R<U the term a(q) is odd. If z is also prime,
12 divides Q₃(q) and three divides the final increment at 3q.
Indeed 3 divides U but cannot divide R. Use the two factorizations
of a(6q) to obtain 3 dividing Q₃(q).

The important lower bound here is U a(q) < a(3q−1). With b=⌈2z/3⌉
and 2b<q, compare Q₃(b) to Q₃(q−1), using both a(b)<a(z)
and a(q−1)=a(q)−1. For the remaining case 4z=3q−1 use base
(q−1)/2 with factors q−1 and 2z. The whole drop thus costs
less than M(3q)/a(q). See [TriDirect](A211384Track22RecoverTriDirect.lean)
and [TriResidue](A211384Track22RecoverTriResidue.lean).

If z≥8838, even a tie requires

    723 Q₂(q) < Q₃(q),    180 Q₂(q) < R.

Choose b even near 2q/3, at least 8838, and d=min(b/2,⌊z/2⌋).
Compare at b using 2q−1,3b and at d using b,2z. This gives

    a(2q−1)² < a(n)a(b),     Q₂(d) U a(b) < a(3q).

Eliminating a(b) and using a(2q)−a(2q−1)≤3a(q) gives
Q₂(d)(Q₂(q)−3)² < Q₃(q)². Now Q₂(d)≥2¹⁹. For 3z<2q
we can instead compare at b=⌈2q/3⌉>z with 2q and 3b,
giving 724 Q₂(q)<Q₃(q).

For every t in [3z,3q) the bound propagated from q must exceed
180 Q₂(q) in the absence of a smaller counterexample. This does
not give an upper bound on the actual recovery below that factor.
See [TriLimit](A211384Track22RecoverTriLimit.lean) and
[TriReturn](A211384Track22RecoverTriReturn.lean).

After RecoverRangeCapacity and the core modules, run

```sh
for suffix in TriEnd TriEven TriPrice TriTight TriHalf TriLift TriFull TriFrame TriRate TriFloor TriSlide TriShift TriLimit TriReturn TriDirect TriResidue
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Removing every prime power from the count of earlier decreases

For a first contact x=2z, y=3q with q prime, 4z≤3q and z≥8838,
consider all indices i in (z,q] with Q₂(i)<Q₂(i−1). Even after
discarding **every prime power**, at least eight such indices
remain, or some remaining index satisfies

    2Q₂(i)<Q₂(i−1),    2a(i−1)<a(i)=M(i),    ω(i)≥3.

Also, either at least 37866 falls occur outside ShiftTriple,
at least eight occur inside ShiftTriple, or one such large jump
occurs inside ShiftTriple. This condition on i means i=rst for
distinct primes r<s and an integer t>1. The third factor may
be another copy of r or s.

For the first assertion, rescale the quotient by a factor of two
for every drop outside the discarded set. Cap the running result
at Q₂(z). Unless there is a large jump, the capped result can
decrease only at discarded indices. At i=pᵏ with p prime and k≥1,
8p² M(i)≤a(i), using the doubling bound for small p and an
earlier product for larger p. Thus the decrease in the capped
result is at most Q₂(z)/(8p²). Each prime gives at most two
indices because q<3z. Summing the inverse squares by telescoping
leaves at least 3Q₂(z)/4 at the end. Seven factors of two cannot
cover a loss by a factor exceeding 180. For the second assertion,
every drop outside ShiftTriple costs at most Q₂(z)/131072 by
the comparison at the half index. See [DownStrong](A211384Track22RecoverDownStrong.lean)
and [DownMany](A211384Track22RecoverDownMany.lean).

The factor 180 can be made arbitrarily large by taking z sufficiently
large. Apply the two comparisons at 2q−1 with d≥z/3. The doubling
record below d/3 can exceed any prescribed bound. Thus for any
fixed c, the quotient must recover from Q₂(q) to more than
c Q₂(q) at **every** t in [3z,3q], including the last endpoint.

Let P count drops at products of two distinct primes in (z,q].
For any fixed c,k and all sufficiently large z, at least one holds.

* Q₂(⌊i/2⌋)<16P at some such semiprime drop i.
* More than k drops occur at ShiftTriple indices.
* At a ShiftTriple drop, c Q₂(i)<Q₂(i−1) and c a(i−1)<a(i)=M(i),
  with at least three distinct prime factors of i.

Indeed cut the interval at each ShiftTriple drop. On each remaining
piece, all prime powers together cost at most one quarter of the
initial quotient, as above. Failure of the first alternative bounds
the total charge from the semiprimes by another quarter. Thus the
total possible factor is at most 2(2c)ᵏ for c≥2. In particular P
must exceed any fixed threshold if both other alternatives fail.
See [DownUniform](A211384Track22RecoverDownUniform.lean) and
[DownAlternatives](A211384Track22RecoverDownAlternatives.lean).
Unbounded counts or jumps are still possible in this argument.

After RecoverTriResidue, FiniteEndSmallStart, InterpShiftSemi and the core modules, run

```sh
for suffix in DownCount DownEight DownPower DownWeighted DownCap DownSum DownBase DownRow DownStrong DownTriple DownMany DownRecord DownUniform DownChoice DownPieces DownArbitrary DownSplit DownTwo DownRange DownAlternatives
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Only semiprimes with an earlier quotient rise need to be counted

Keep the same first contact with x=2z, y=3q, q prime and 4z≤3q.
In (z,q] let L count the drops at products i=rs of two distinct
primes r<s for which Qᵣ(s−1)<Qᵣ(s). For fixed c,k and sufficiently
large z, at least one of the following holds.

* Some such product has Q₂(⌊i/2⌋)<32L.
* More than k drops occur at ShiftTriple indices.
* At a ShiftTriple drop, c Q₂(i)<Q₂(i−1) and c a(i−1)<a(i)=M(i),
  with at least three distinct prime factors of i.

The first possibility forces L to exceed any fixed bound for large
enough z. In particular, the earlier rises are necessary even if
there are arbitrarily many semiprime drops of the other kind.
See [HalfResult](A211384Track22RecoverHalfResult.lean).

For a prime s and **any** integer 1<r<s, put i=rs. Then

    Qₚ(i−1) Qᵣ(s−1) (a(s)−1) < Qₚ(i) Qᵣ(s) a(s)

for p>0. If Qᵣ(s)≤Qᵣ(s−1), monotonicity and a(s)=a(s−1)+1
give a(s)(a(i)−a(i−1))≤a(i). Normalize the running quotient
by capping it at the initial value. For i>8838², the charge from
this step is at most 1/a(s)≤1/(8s³) of that initial value.
At most s products use the same s, so the total costs at most
one eighth. The powers cost one quarter as before. Failure of
the first alternative limits the remaining semiprimes to one
eighth. Thus a factor of two still suffices on each piece without
a ShiftTriple drop. See [HalfTotal](A211384Track22RecoverHalfTotal.lean)
and [HalfPiece](A211384Track22RecoverHalfPiece.lean).

After RecoverDownAlternatives and the core modules, run

```sh
for suffix in HalfLift HalfCap HalfRow HalfTotal HalfSplit HalfSum HalfPiece HalfRange HalfResult
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Two intervals of large recoveries and a prime count at a strict loss

At FirstTie n z (2z) (3q) with q prime, 4z≤3q and z≥6, suppose
R=Q₂(3q) is strictly smaller than U=Q₂(z). Put b=⌈2z/3⌉.
Then a(q) is odd, 4 divides Q₃(q), and

    2a(q)<a(3q)−a(3q−1),    Q₃(q)≤2U,    a(z)<2a(b).

Indeed Q₂(3q−1) is strictly above U. The full drop costs at
least two units, so a(3q−1)<2R a(q). Adding at most 4a(q)
and using divisibility by four gives Q₃(q)≤2U. Compare Q₃(b)
with Q₃(q), or use base (q−1)/2 if 4z=3q−1. See
[SlowCharge](A211384Track22RecoverSlowCharge.lean) and
[SlowBase](A211384Track22RecoverSlowBase.lean).

Now take 2z≤q. Also a(3z)<2a(2z) and a(⌊3q/2⌋)<2a(q).
For z≥6630 there is a large jump at a composite in each of
(z,2b] and (⌊3q/2⌋,4z], as quantified by
[SlowFour](A211384Track22RecoverSlowFour.lean). The doubling
quotient has to fall far below U on two intervals.

* For 2b≤i and 2i≤3z, we have Q₂(b)Q₂(i)<4U.
  Thus 131072 Q₂(i)<U when z≥6630. For 4i≤3q in place of
  2i≤3z the right side becomes 8U.
* For 2z≤i≤q and z≥8838 we have 181 Q₂(i)<U. In particular
  181 a(4z)a(z)<a(2z)². Here Q₂(i)<2Q₂(q), by the slow
  growth between 2z and q, and 724 Q₂(q)<Q₃(q).

For any fixed c and all sufficiently large z, every i in
[2b,⌊3q/4⌋] or [2z,q] and every t in [3z,3q) must satisfy
c Q₂(i)<U<Q₂(t). A bound of c Q₂(i) or less for even one
of these returns forces an earlier exception. See
[SlowUniform](A211384Track22RecoverSlowUniform.lean).

There is also a constraint on the two slow intervals themselves.
For b<p≤l≤3z/4 with p prime and p≡7 mod 9, set s=(4p−1)/3.
The step at s costs at least two since s≡9 mod 12. The step
at p costs one and a(s)<2a(p). Thus Q₄ must rise at p or Q₃
must fall at s, since 4(p−1)=3(s−1) and 3s<4p. For z≥40
each such prime costs more than a(b) in the sum of increments at
scale four plus Q₃(q)−1 times the increments at s. Summing gives
fewer than 4U such primes. The exact sum in
[SlowSum](A211384Track22RecoverSlowSum.lean) allows applying the
test on a shorter prefix. The costs can still fit the bounds.

After RecoverHalfResult and the core modules, run

```sh
for suffix in SlowCharge SlowBase SlowBand SlowLong SlowReturn SlowFour SlowLow SlowUniform SlowPrime SlowMark SlowSum SlowCount
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A composite jump that requires simultaneous rises and a large recovery

At the strict loss of the preceding section take q≥2z,
b=⌈2z/3⌉ and 2b≤t≤3z/2. Let S be the sum of Δa(i) over
z<i≤t with Q₂(i)<Q₂(i−1). Then

    a(2z)a(t) ≤ a(2t)(a(z)+S),    a(t) < 2(a(z)+S).

The first inequality holds at every scale in place of two.
Track the reciprocal quotient over one step and charge the
actual increment only where the quotient falls. The second
uses a(2t)≤a(3z)<2a(2z). For z≥6630 the doubling record at b
gives 262144a(z)<a(t). Thus a(t)<3S.

Suppose z≥8838². Remove all prime powers and all products
i=rs with 1<r<s, s prime, Qᵣ(s)≤Qᵣ(s−1). Prime powers cost
at most a(t)/4 by summing over the prime bases. Products of the
specified kind cost at most a(t)/8 since a(s)≥8s³ and there are
at most s products for each s. The remaining sum still exceeds
a(t)/9. Discarding terms with 18a(i)<a(t) costs at most a(t)/18
by telescoping. In particular some remaining composite i satisfies

    Q₂(i)<Q₂(i−1),    a(t)≤18a(i),    a(t)<18(t−z)Δa(i),
    a(i)/M(i)<18(t−z),    Q₂(b)Q₂(i)<72Q₂(z).

At every i=rs with 1<r, s an odd prime, the prime step gives
Δa(i)≤max(0,Qᵣ(s)−Qᵣ(s−1))a(s)+Qᵣ(s). Thus

    Qᵣ(s) < 36(t−z)(Qᵣ(s)−Qᵣ(s−1))

whenever a(s)≥36(t−z). This holds simultaneously for all
prime divisors s with 18z≤s³, and for each fixed k, for all
s with i≤sᵏ once z is sufficiently large. For any fixed c the
same i also satisfies c Q₂(i)<Q₂(z)<Q₂(v) for every 3z≤v<3q.
Without a smaller exception, both growth bounds starting at i
must allow this return. [JumpRequired](A211384Track22RecoverJumpRequired.lean)
does not establish a violation.

After RecoverSlowCount and FiniteRatioPower and the core modules, run

```sh
for suffix in JumpCover JumpTop JumpMass JumpForce JumpPowers JumpQuiet JumpRest JumpSelect JumpResult JumpInner JumpDivisor JumpDegree JumpRecord JumpRequired
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A required recovery from a product with a third factor through base 174756

Suppose FirstTie n z (2z) (3q), q prime, 2z≤q, Q₂(3q)<Q₂(z).
Set b=⌈2z/3⌉. If 6630≤z≤174756, there is i in (z,2b] with
two distinct prime factors and a further factor greater than one,
possibly sharing a prime with the other two. It satisfies

    4a(b)<Δa(i),    a(2b)≤18a(i),    Q₂(i)<Q₂(i−1),
    7281 Q₂(i)<Q₂(z)<Q₂(v)     for every 3z≤v<3q.

The conclusion also holds without the upper cutoff whenever
9(2b−z)+5≤Q₂(b). The proof uses a direct sum. If every drop
with 18a(i)≥a(2b) costs at most 4a(b), then

    18S ≤ 72(2b−z)a(b)+a(2b).

But a(2b)<2(a(z)+S) and a(z)<2a(b), giving
Q₂(b)<9(2b−z)+5. The known lower bound at 1473 contradicts
this for the indicated range. All prime powers and products of
two primes have modulus at most 4a(b) in this interval, forcing
the third factor. [CostFinal](A211384Track22RecoverCostFinal.lean)
also shows that without an earlier exception both growth bounds
must allow **every** one of the indicated recoveries from this i.

There is a second test at any b with 2z≤3b and 4b≤3z. Set
k=24(2b−z). In the absence of an earlier exception, if no
ShortJump with a third factor allows all those recoveries,
then Q₂(b)<k and a(z)<2b k^(3⌊log₂ b⌋). Indeed every Q₂(d)
for 4d≤b+2 is then bounded by k by strict earlier comparison.
See [CostRange](A211384Track22RecoverCostRange.lean).
The argument does not exclude a large jump at a product with
a third factor. Nor does it force a violation of the growth bounds.

After RecoverJumpRequired and FiniteSquareTripling and the core modules, run

```sh
for suffix in CostSemi CostPrefix CostShort CostReturn CostRange CostSum CostBig CostFinal
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### What is still needed for descent from a quotient decrease

[CostDescent](A211384Track22RecoverCostDescent.lean) proves that
a failure of Prior N forces Earlier N under two explicit hypotheses.

1. Every first contact below N without an earlier exception falls
   into the strict loss case of CostFinal, including its size or
   record hypothesis.
2. For each candidate jump from that theorem, at least one
   v in [3z,3q) has combined growth bound at most Q₂(z).

Both hypotheses are open. The first is deliberately strong.
Treating the other first contacts separately would also suffice.
Even this conditional theorem starts with a quotient decrease.
To finish by descent one must separately treat a putative first
exception for which Prior continues to hold.

After RecoverCostFinal and the core modules, run

```sh
for suffix in CostDescent
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A larger unconditional doubling record

Write L=⌊log₂ k⌋ and h=⌊log₂ L⌋+1. For every k≥2^512 there is
an integer d>1 with

    d ≤ 2^C,    Q₂(d)^(13h+1) > 2^E,
    C = k + 2^⌊L/2⌋ + 13h,    E = k − 2^⌊L/2⌋ − 8L.

[StepRecord](A211384Track22RecoverStepRecord.lean) proves this
without a first counterexample or a quotient hypothesis. Compared
with the earlier record, the exponent on Q₂ loses one logarithm.
The cutoff is much larger.

Suppose Q₂≤r up to 2^C. Put m=13h. If p is a prime up to 2^(m+1),
doubling repeatedly bounds Qₚ by r^(m+1) on a shorter prefix.
If Qᵤ changes across an adjacent pair, factor u and use a change
at a single prime on some scaled interval. This bounds the
number of changes for each smooth u by

    τ(u) r^(m+1) (1 + ⌊log₂ a(2^(C−m))⌋).

Here τ counts positive divisors. The full size of u does not
enter the exponent on r. See [StepCount](A211384Track22RecoverStepCount.lean).

Consider ratios K/L′ a little above one. For a prime p≥3, if
the step at t=⌊Kp/L′⌋ fits inside the scaled prime step and
t≡9 mod 12, either a(t)≥2a(p) or one of the two quotients
changes. The extra growth costs a doubling on a short interval.
To find enough fits, use J((Kp+3L′) mod 12L′)<12L′. Count this
test over a complete period with a weight that can itself be
another test. For at least DJ ratios, assume each denominator
contains a divisor at least DJ coprime to its numerator and
to 12 times any specified other denominator. The divisor can
depend on the pair. Cauchy–Schwarz bounds the fraction of
inputs missing every test by 3/(D+2). See
[StepWeight](A211384Track22RecoverStepWeight.lean) and
[StepMiss](A211384Track22RecoverStepMiss.lean).

To construct the ratios, put n=⌊L/h⌋. The (n+1)st difference
of log near 2^(10h) supplies a smooth fraction just above one.
The mean value theorem gives its logarithm as n! divided by
a product of n+1 consecutive real numbers. Multiply by ratios
of products of 20L distinct primes raised to the power 14L.
Select a short interval of such products and use the largest
as the common numerator. Group denominators by their intersection
with that numerator. Each pair retains a prime power for the
weighted count. Choose the input length to be a multiple of
all periods, and compare the number of fits with the elementary
lower bound for the prime count. See
[StepLog](A211384Track22RecoverStepLog.lean),
[StepSelect](A211384Track22RecoverStepSelect.lean) and
[StepPlan](A211384Track22RecoverStepPlan.lean).

Under Prior n, for 2^(4k)≤x<n we now have 2^(k²)≤a(x)^(13h+1).
Before a first contact, every b≥3·2^C with 2b<n satisfies the
record inequality at b. In the strict loss case with q≥2z,
z≥5·2^C and 2⌈2z/3⌉≤t≤3z/2, a RestJump i in (z,t] satisfies

    2^E Q₂(i)^(13h+1) < (72 Q₂(z))^(13h+1).

If there is no earlier exception, the same strict inequality
holds with the combined growth bound from i to **any** v in
[3z,3q) in place of Q₂(z). The same jump forces a rise at
each prime factor s≥2^(4k′) with (18z)^(13h′+1)≤2^(k′²),
where k′≥2^512 and h′ is defined from k′ as above. See
[StepGrowth](A211384Track22RecoverStepGrowth.lean) and
[StepReturn](A211384Track22RecoverStepReturn.lean). These bounds
still allow the quotient to recover enough to meet every test.

After RecoverCostDescent and the core modules, run

```sh
for suffix in StepFactor StepCount StepFit StepResidue StepBlock StepTranslate StepWeight StepPair StepMoment StepMiss StepCover StepPrice StepLog StepBounds StepAnchor StepCluster StepProducts StepSelect StepFamily StepPeriod StepPlan StepBudget StepBits StepSupply StepFitBits StepRecord StepGrowth StepReturn
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A small prime factor and a count of the large semiprime jumps

Consider the strict loss case of StepReturn with z ≥ 8838²,
b ≥ ⌈2z/3⌉ and 4b ≤ 3z. Select all i in (z,2b] with

    Q₂(i) < Q₂(i−1),    18a(i) ≥ a(2b),    18z Δa(i) > a(2b)

after removing prime powers and QuietProduct indices. Write P
for this set. By [RoughSum](A211384Track22RecoverRoughSum.lean),
36 times the sum of the jumps over P exceeds a(2b). Indeed the
discarded small terms telescope to at most a(2b)/18, while the
discarded small jumps cost at most a(2b)/36. Before these two
removals the sum exceeds a(2b)/9.

If no i in P is a ShiftTriple then

    144 |P| > Q₂(b),    5184 Q₂(z) > Q₂(b)².

Every index in P has the form i=rs for primes r<s, with
Qᵣ(s−1)<Qᵣ(s), Q₂(b) ≤ 72 Q₂(i) and Q₂(b)Q₂(i) < 72 Q₂(z).
The lower bound follows from the modulus and multiplier bound
at a fall. The upper bound uses a(2i)<2a(2z) and a(z)<2a(b).
See [RoughPaid](A211384Track22RecoverRoughPaid.lean) and
[RoughCount](A211384Track22RecoverRoughCount.lean).

Take k=⌊32⌊log₂ z⌋/33⌋ with k≥2^512, and use L,h,E as in
StepReturn. Then (144 |P|)^(13h+1) > 2^E and r < 3·2^(14h)
at **every** such product. Otherwise take d=2^(14h). The earlier
comparison gives a(r)a(s) ≤ a(⌊i/d⌋)a(d). Iterating the new
doubling bound from ⌊i/d⌋ through d⌊i/d⌋ gives enough growth
to pay for 18z a(d), using a(d)<2^(d²). This would imply
18z M(i) ≤ a(i), contrary to selection. See
[RoughScale](A211384Track22RecoverRoughScale.lean),
[RoughBits](A211384Track22RecoverRoughBits.lean) and
[RoughJump](A211384Track22RecoverRoughJump.lean).
The argument permits many products with the same small prime.

After RecoverStepReturn and the core modules, run

```sh
for suffix in RoughScale RoughBits RoughJump RoughSum RoughPaid RoughCount
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Keeping the prime support of the close fraction fixed

For L ≥ 1024 put F=2^(8L), G=2^(2097152 L),
Y=2^4097 and M=2^(2^⌊3L/4⌋). There are positive integers
A,B ≤ M supported on primes ≤ Y satisfying

    1 + 1/G ≤ A/B ≤ 1 + 2/F.

The key is a lower bound for a linear form in 32 logarithms.
Let 2^4096 ≤ b ≤ 2^4097−33, let n>0 be even, and take integers
uⱼ with |uⱼ| ≤ 2^n for 0 ≤ j < 32, at least one nonzero.
[LogSeparate](A211384Track22RecoverLogSeparate.lean) proves

    |Σⱼ uⱼ log((b+j+1)/(b+j))| ≥ 2^(−540000 n).

Use the integer polynomial P whose jth factor is
((X−b−j)(X−b−j−1))^eⱼ with eⱼ=n+1 for negative uⱼ and n
otherwise. On each open interval (b+j,b+j+1), uⱼP is
nonnegative. Sum the endpoint differences of an antiderivative
of P(X)/X^(n+1), weighting by uⱼ, and multiply by the least
common multiple D of 1 through 128n. The mean value theorem on
the whole intervals gives an upper bound of 1/2. On the middle
half of any interval with nonzero weight, each linear factor
has absolute value ≥1/4. This gives a lower bound of
2^(−9000 n−1) for the scaled sum.

At each endpoint v, (X−v)^n divides P. Consequently v^n
divides v^i times coefficient i, which clears the negative
powers in the rational part of the antiderivative after
multiplication by D. The scaled sum equals an integer plus the
linear form times D times coefficient n. The latter multiplier
has absolute value ≤ 2^(530000 n), giving the separation.

Set b=2^4096, n=2L and E=2^⌊L/2⌋. Cluster the integers

    ∏ⱼ (b+j+1)^vⱼ (b+j)^(E−vⱼ),    0 ≤ vⱼ < E.

Two different vectors land in one multiplicative interval of
relative width 1/F. The separation estimate applied to their
difference gives the other inequality after ordering them. See
[LogAnchor](A211384Track22RecoverLogAnchor.lean).

After RecoverRoughCount and the core modules, run

```sh
for suffix in LogPrimitive LogClear LogBlock LogSign LogSize LogRate LogMean \
  LogTotal LogSeparate LogBox LogVector LogAnchor
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A fixed exponent for the doubling record

For every w with ⌊log₂ w⌋ ≥ 2^1025 there is a d with

    2 < d,    3d ≤ w,    w < Q₂(d)^4352.

This is unconditional. Given FirstTie n z x y and 2w<n, it also
implies w < Q₂(w)^4352 by the strict earlier comparison.
See [PowerIndex](A211384Track22RecoverPowerIndex.lean).

Here is the sharper estimate used to get it. For k≥2^1024
take L=⌊log₂ k⌋, t=2^(⌊3L/4⌋+2). Then some d>1 satisfies

    d ≤ 2^(4120+k+t),    Q₂(d)^4121 > 2^(k−t−8L).

Use the previous close fraction A/B. For the supplementary
fractions take a pool of g=2^26 primes above 2^4097 and at
most 2^4121. Put E=2^⌊L/4⌋, H=4194304 L, D=12k, J=24G,
R=DJ. Cluster products ∏ p^(H vₚ), 0≤vₚ<E, at relative
width 2^(−H). There are more than ((gE+1)R)² vectors in
one cluster. Fix one pivot and form the coordinatewise
positive and negative parts of the differences with the
pivot. Together the two parts recover the original vector,
so their union has more than (gE+1)R distinct members.
Use either part as denominator and the opposite part as
numerator, multiplying the resulting ratio by A/B. Both
orientations satisfy the required bounds by
[PowerScale](A211384Track22RecoverPowerScale.lean).

Choose R denominator vectors of equal total. For any two
different ones v,w some prime p has wₚ>vₚ. The period for
w is md with d=p^H≥R. The period for v divides mc for c
the product of its non-p factors from the pool. Also d is
coprime to c and to the numerator for w. This more general
form of [StepPair](A211384Track22RecoverStepPair.lean)
allows the same second moment bound even for shared
primes. All periods divide 12B ∏ p^(HE). The size and
price checks are in [PowerSize](A211384Track22RecoverPowerSize.lean)
and [PowerRecord](A211384Track22RecoverPowerRecord.lean).

Build with the updated RecoverStepPair and RecoverStepProducts
in the earlier sequence. After RecoverLogAnchor, run

```sh
for suffix in PowerDiff PowerSelect PowerSpace PowerScale PowerPlan PowerBudget \
  PowerSupply PowerSize PowerRecord PowerIndex
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### How many tripling recoveries are required

Write U=Q₂(z), K=⌊log₂ z⌋+1. Here SlowLoss means a first
contact at (n,z,2z,3q) with q prime, 6630≤z, 2z≤q and
Q₂(3q)<U. Under these hypotheses:

* For fixed m≥4353 and sufficiently large z, every paid
  fall in (z,2b], ⌈2z/3⌉≤b≤3z/4, outside ShiftTriple
  has the form r·s for primes r<s with r<3·2^m. In the
  absence of paid ShiftTriple indices, one r occurs in a
  family S satisfying Q₂(b)<144·3·2^m·|S| and
  b<(144·3·2^m·|S|)^4352. See
  [PowerGate](A211384Track22RecoverPowerGate.lean) and
  [PowerCrowd](A211384Track22RecoverPowerCrowd.lean).
* Fix C>0, M a positive multiple of 9 and c coprime to M
  with c≡7 mod 9. For all sufficiently large z with U≤Cz
  there is a set T of primes p≡c mod M, 7z/10<p≤11z/15,
  with z<120φ(M)|T|K. Every p in T supplies the following
  pair of indices and forced recovery. See
  [MarkResult](A211384Track22RecoverMarkResult.lean).

      s=(4p−1)/3,  t=(2p+1)/3,  s+1=2t,
      U ≤ Q₃(s) < Q₃(s−1) < 2U,
      a(i−1) < Q₃(s)·(a(i)−a(i−1))  for i=s,t,
      Q₃(s−1) < Q₃(v)   whenever 2s−2 ≤ v and 3v<n.

  In the absence of an earlier counterexample, bothBounds
  from s to v must also exceed Q₃(s−1). Taking M=3465,
  c=2194 ensures 15 divides s and 77 divides t, so both
  indices have at least three prime factors counted with
  multiplicity and at least two distinct prime divisors.
  See [MarkExplicit](A211384Track22RecoverMarkExplicit.lean).

For the count, Q₂(p)Q₂(2p)<4U. There is a similar bound
for Q₂(t)Q₂(⌈2z/3⌉). The polynomial record makes each
factor exceed any fixed polynomial in K for large z.
An increase in Q₄ at p requires an increase in one of the
two doubling factors. Count these and the increases in
Q₂ at t by charging disjoint intervals of growth. Each
loss count is at most the corresponding quotient cap
times ⌊log₂ a(3z)⌋+1, which is at most 10K² for U≤z².
The prime number theorem for the fixed progression then
leaves enough p to apply [MarkPair](A211384Track22RecoverMarkPair.lean).
This argument does not show that any recovery is impossible.

MarkCircle, MarkSmooth, MarkAux, MarkWiener, MarkCheb and
MarkPNT include Apache-2.0 code adapted from Mathlib v4.36.0
(commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842). They
backport the required result to the Lean 4.33.1 environment.
The individual files give source paths and authors.

After RecoverPowerIndex, build in this order.

```sh
for suffix in PowerRepeat PowerGate PowerCrowd MarkHalf MarkCap MarkCharge \
  MarkSelect MarkPair MarkCircle MarkSmooth MarkAux MarkWiener MarkCheb \
  MarkPNT MarkPopulation MarkDensity MarkHeight MarkFilter MarkFew MarkResult MarkExplicit
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Composite chains reaching almost to the square root

For every SlowLoss, even without the linear bound on U,

    Q₂(i) ≤ ⌊√(4U)⌋     for 2<i≤z/4.

Take j=max(3i,⌈2z/3⌉). Both Q₂(j) and Q₂(2j) strictly
exceed Q₂(i), while their product is below 4U by the
two slow intervals. See [ChainRoot](A211384Track22RecoverChainRoot.lean).

Under the hypotheses on C,M,c and U from MarkResult,
fix any natural e. For all sufficiently large z, take

    k = ⌊e ⌊log₂ z⌋/(2e+1)⌋,    iⱼ = ⌈s/2ʲ⌉.

There is a set of primes as in MarkResult, now of size
greater than z/(240φ(M)K), such that for every p in the
set and **every** j from 0 to k, iⱼ is composite with

    a(iⱼ−1) < Q₃(s)·(a(iⱼ)−a(iⱼ−1)),    m(iⱼ) ≤ Q₃(s).

Here m denotes the greedy multiplier. A rise in Q₂ at
iⱼ can interrupt the transfer to this step. The total
number of s lost to such interruptions after the first
halving is at most

    (2^(k+1)−1) ⌊√(4U)⌋ (⌊log₂ a(3z)⌋+1).

Each rise affects at most 2ʲ inputs at level j. This is
small enough to retain the displayed count. The lower
bound of degree 19 excludes prime indices on each retained
chain. See [ChainResult](A211384Track22RecoverChainResult.lean).

Without assuming U≤Cz, [ChainUpper](A211384Track22RecoverChainUpper.lean)
gives the same conclusion for M=3465, c=2194 or else an
i in (z,2z] satisfying ShiftTriple, with increment above
4a(z) and the required Q₂ recovery to every v in [3z,3q).
Indeed, without such a large jump every step on (z,2z]
is at most 4a(z), so U≤4z+1. Neither branch is excluded.

After RecoverMarkExplicit, run

```sh
for suffix in ChainBase ChainRoot ChainCount ChainJump ChainDepth ChainResult ChainUpper
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Nearly linear records for the doubling and tripling quotients

Write K=⌊log₂ w⌋ and L=⌊log₂ K⌋+1. For every sufficiently
large w, there are p in {2,3} and i>1 with

    p i ≤ 2w,       Qₚ(i) > 2^(K−80000L).

This is unconditional. [ScaleRecord](A211384Track22RecoverScaleRecord.lean)
excludes a simultaneous cap on both quotients. The theorem
does not specify which of the two quotients sets the record.

The argument transports the interval [p−1,p] at a prime
p through integer dilations and contractions. A small record
bounds the number of changes in the two quotients. Away from
those changes we can compare the relative increment at a
well-placed composite t to the relative increment at p.
The prime step is 1, the chosen composite step is at least
2, and the height estimate lets us arrange a(t)<2a(p).
These facts contradict the comparison.

* [ScaleLog](A211384Track22RecoverScaleLog.lean) gives a
  lower bound on the separation of u log 2 and v log 3.
  The integral approach was inspired by W. Zudilin's
  [essay on irrationality measures of logarithms](https://www.math.ru.nl/~wzudilin/PS/pi.pdf).
  Here one polynomial changes sign at 3 between the two
  integration intervals. The coefficients at the logarithms
  cancel in a suitable combination, and the two integral
  contributions reinforce one another.
* [ScaleWord](A211384Track22RecoverScaleWord.lean) and
  [ScalePass](A211384Track22RecoverScalePass.lean) implement
  approximate ratios with bounded intermediate scales. A
  large initial dilation absorbs all the rounding errors.
* [StripBlocks](A211384Track22RecoverStripBlocks.lean)
  counts the integers missed by all the ratios. Each ratio
  uses a separate prime denominator for its rational
  approximation. Pairwise residue counts control the
  second moment, including the ends of incomplete periods.
* [StripBudget](A211384Track22RecoverStripBudget.lean)
  compares the total losses to a lower bound for the number
  of primes. All estimates hold at once for large enough w.

After RecoverChainUpper and its predecessors, run

```sh
for suffix in ScaleDen ScalePoly ScaleWeight ScaleMean ScaleMass \
    ScaleForm ScaleLog ScaleWord ScaleChange ScaleMove \
    ScaleRound ScaleOrder ScalePass ScaleFit ScalePrice \
    ScaleStrip ScaleSample ScaleChoose StripCount StripError \
    StripMoment StripBlocks StripPrice StripSupply StripBudget \
    ScaleRecord
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Excluding linear growth in every sufficiently large slow loss

For any fixed natural c, at a first contact (n,z,x,y)
and all sufficiently large t we have

    c t³ < Q₂(t)⁵    if 2t<n,
    c tᵐ < Q₃(t)ᵐ⁺¹  if 3t<n, for each fixed natural m.

By [ScaleTransfer](A211384Track22RecoverScaleTransfer.lean)
and [ScalePower](A211384Track22RecoverScalePower.lean), take
a doubling or tripling record on a fixed initial fraction of
the prefix. Compare five triplings with eight doublings and
use strict growth at earlier comparisons. More generally
one can use any 3ᵘ≤pᵛ for p≥2 to transfer the record to Qₚ.

In particular, at SlowLoss and for all sufficiently large z,

    c z⁶ < Q₂(z)⁵,    c z < Q₂(z).

Apply the square-root upper bound to Q₂(⌊z/4⌋). This eliminates
the entire linear alternative in ChainUpper. There must be an
i in (z,2z] satisfying ShiftTriple with increment above c a(z),
Q₂(i)<Q₂(3q), and the recovery required at every v in [3z,3q).
See [ScaleSlow](A211384Track22RecoverScaleSlow.lean) and
[ScaleSurge](A211384Track22RecoverScaleSurge.lean).

For ⌈2z/3⌉≤b≤3z/4, each selected fall in paidFalls z (2b)
outside ShiftTriple now has i=2s for a prime s>2 with
Q₂(s−1)<Q₂(s). Two doublings dominate a linear factor, which
eliminates factorizations with smaller prime at least five.
At 3s the same argument uses a(2s)≤a(z)<2a(b), comparing
the two doubling quotients at s and b. In particular, if no
selected fall satisfies ShiftTriple, their count N satisfies

    Q₂(b) < 144 N,    c z³ < N⁵.

See [ScalePaid](A211384Track22RecoverScalePaid.lean).

### A superlinear recovery at a large fall when 3q≥7z

Write j=⌊q/12⌋. It suffices to have 4z²<(3q+1)·3j, which
holds throughout 3q≥7z. At SlowLoss with z sufficiently
large, for every fixed natural c there is an i satisfying

    z < i ≤ 9j,        ShiftTriple i,       a(9j) ≤ 6a(i),
    c a(z) < a(i)−a(i−1),    Q₂(i)<Q₂(i−1),    c z Q₂(i)<Q₂(z).

For all 3z≤v<3q, Q₂(v)>Q₂(z). With no earlier counterexample,
the combined bound starting at i must also exceed Q₂(z).

Indeed a(z)<4a(3j) by comparing 2z twice over base 3j.
Then a(z)²<16a(9j)a(j) by comparing 3j twice over j.
Since 4j≤z, two doublings from j show that a(9j)/a(z)
exceeds any fixed multiple of z. Meanwhile a(18j)<4a(2z).
Charge growth to the actual falls and separate off those
with 6a(i)<a(9j). The remaining sum gives the asserted i.
See [ShoreJump](A211384Track22RecoverShoreJump.lean) and
[ShoreRange](A211384Track22RecoverShoreRange.lean).
This does not yet exclude such a recovery.

After RecoverScaleRecord, run

```sh
for suffix in ScaleMargin ScaleTransfer ScalePower ScaleSlow ScaleSurge \
    ScaleFour ScaleSmall ScalePaid ShoreBase ShoreMass ShorePeak ShoreJump ShoreRange
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### A quadratic bit length and superpolynomial exceptional factors

Suppose Prior N holds. For fixed natural c,k,m and positive l with
3ᵐ < kˡ, all sufficiently large z, k < p and pz ≤ N, we have

    c zᵐ < Qₚ(z)ˡ.

Use [PriorStrip](A211384Track22RecoverPriorStrip.lean) to transport
a tripling record to any multiple of its index. Taking an odd
multiple just above z gives Qₖ(i) ≤ Qₚ(z) if 2ki ≤ z.
Repeat both comparisons and amplify the strict inequality on the
scales. See [PriorSharpen](A211384Track22RecoverPriorSharpen.lean).
In particular if 3ᵐ+1 < p, Qₚ(z) exceeds any fixed multiple of zᵐ.

For all sufficiently large x ≤ N,

    2^⌊log₂ x⌋² < a(x)³².

Take i = ⌊(⌊log₂ x⌋−1)/3⌋. A tripling record with Q₃(d)²>2ⁱ at
d≤2ⁱ can be used i times starting at the first multiple of d
above or equal to 2ⁱ. This proves [PriorHeight](A211384Track22RecoverPriorHeight.lean).
Hence for any fixed m, z^(m ω(z)) < a(⌊√z⌋) for all sufficiently
large z ≤ N by [PriorRoot](A211384Track22RecoverPriorRoot.lean).

At a Peak with the one-sided test passing at Y+2, Y=a(z−1)
and Y<2(J+1) where J=slots, take p≥3. For any fixed m and
sufficiently large z, some prime r dividing z satisfies

    r≠p,    r≤p^rootIndex(p,z),    zᵐ<Fₚ(r).

Apply the root packet argument to the product of all the indicated
Fₚ(r). See [PriorExcess](A211384Track22RecoverPriorExcess.lean).

### Simultaneous lower bounds without a cutoff on the side primes

Retain the Peak and test hypotheses above, now allowing p=2.
Fix m and take z sufficiently large, 0<c≤z^(m ω(z)).
In the notation of FiniteJointLossOrigin, take 3≤b≤⌊log₂(z)/5120⌋.
The same pair of earlier multipliers and prime power w>b
can be chosen with the following stronger conditions at every
prime r dividing z/i and s dividing z/j.

    zᵐ < R(r),    zᵐ < C(s),    (rs)ᵐ < V(r,s),    w | V(r,s).

Indeed put in the common divisor all rows, columns and cells at
or below the respective thresholds. Their product is bounded by
z^(4m ω(z)), since the product of the primes on either side is at
most z. After c and the factors outside the two ranges are also
included, the residual common factors at all pairs cannot divide
any one positive integer B with B⁵¹²≤z. Apply this with B=lcm(1,…,b).
See [PriorPowerShare](A211384Track22RecoverPriorPowerShare.lean)
and [PriorSupply](A211384Track22RecoverPriorSupply.lean).

More generally, if they all divide a positive B≤zᵏ, then some
prime r dividing z satisfies

    r < 2^(1024k),    ⌊log₂ z⌋ < 1024k 2^(1024k) vᵣ(z).

Replace the chain length 2⌊log₂ z⌋−1 by 2Ω(z)−1. The large primes
contribute at most ⌊log₂ z⌋/(1024k) to Ω(z) when k is positive.
See [PriorDepthTest](A211384Track22RecoverPriorDepthTest.lean).

Finally write Iₚ for jointStepLcm(p,z), T for the gcd of the
requirement with lcm(multiplier(pqz),lossDiv(p,q,z)), and
H=1+⌊log₂⌊log₂(z−1)⌋⌋. Uniformly for all p≤q, for sufficiently
large z at a passing high-slot Peak,

    zᴴ < gcd(Iₚ,T)^200000000,    z < gcd(Iₚ,I_q,T)^128.

The first bound uses p < 32(2⌊log₂(z−1)⌋+6)², since otherwise
the square upper and lower bounds at z contradict each other.
Take k=3H in the exact joint allocation and apply the quadratic
bit length to its bound on the smaller side alone.
The second bound also holds whenever Y<16 requirement(p,q,z),
in either orientation. These are bounds on common multiples
formed from earlier steps. A single shared prime power need
not account for the whole bound. See
[PriorRevenue](A211384Track22RecoverPriorRevenue.lean)
and [PriorFull](A211384Track22RecoverPriorFull.lean).
These necessary conditions leave the general descent open.

After RecoverShoreRange and the FiniteJointLoss modules, run

```sh
for suffix in PriorStrip PriorPower PriorScale PriorSharpen PriorFactor \
    PriorHeight PriorRoot PriorExcess PriorCosts PriorBudget PriorPowerShare \
    PriorGrid PriorSupply PriorDepth PriorChain PriorDepthTest PriorAxes PriorRevenue PriorFull
do
  f=A211384Track22Recover$suffix
  lean --root="$src" -o "$f.olean" "$src/$f.lean" || exit 1
done
```

### Large jumps through five million

[EdgeGrid](A211384EdgeGrid.lean) and [EdgeMarks](A211384EdgeMarks.lean)
cover 25<d≤5000000 by 904 intervals. On each nonsingleton interval
(b,e], the inequality 2a(e)≤3a(b) controls every jump by monotonicity.
For the other steps the kernel checks divisibility and, when the
two terms are coprime, an explicit modular inverse using the verified
[term reader](A211384GreedyReader.lean).

For X=a(d), Y=a(d−1) in this range, **2X>3Y** implies 6∣X,
and **X>2Y** implies 15120∣X. Moreover any w with Xw≡1 modulo Y
satisfies Y<170w and Y≤w². [EdgeFinite](A211384EdgeFinite.lean)
therefore excludes **X=2Y+1 for every 3≤d≤5000000**.
For even d≥3, such an identity would require d>5000000,
4∤d and a prime factor of d greater than 131.

For bad kd with k≥2 and 26≤d≤5000000, 2X>3Y and Y dividing both
a(kd−1) and a((k−1)d), the inverse bounds apply to w=R(k,d)
even when kd is arbitrarily large. In particular w≤2 is impossible.

### Half-interval tests for unrestricted prime-square terms

Suppose p=2j+1 is prime and p² is bad. Set X=a(p), Y=X−1, F=a(j),
K=Y/F, B=a(p²−1)=Y(XH+1) and C=a(p(p−1))=YXc. For d<e with
p∣d∣p(p−1) and p−1∣e∣p²−1, let u=C/a(d), v=B/a(e).
[ProngQuotient](A211384ProngQuotient.lean) gives v(a(e)−a(d))=Y+XL,
where gcd(Y,v a(d)/X) divides L. If L=0 then u=v divides both Y and
H+1 and C+X=a(p²).

Take d=pj and e=d+j. Now u and v are the doubling quotients at d
and e. [ProngHalf](A211384ProngHalf.lean) gives three possibilities.

* u=v divides c gcd(K,H+1).
* B−C>a(e).
* At some d<i≤e the doubling quotient falls to v and stays there.
  Then H(a(i)−a(i−1))>F², H M(i)>F² and a(i)≤v M(i).

If H≢2 modulo 3 and B−C≤a(e), every r in [d,e] with 3∤a(r) forces a
drop after r, followed by a prime-free interval ending at e. This
applies in particular to prime r. See [ProngDrop](A211384ProngDrop.lean).

Suppose **C+X=a(p²)**. Then [ProngShort](A211384ProngShort.lean)
excludes the second possibility. If u=v, [ProngConstant](A211384ProngConstant.lean)
gives v∣gcd(K,H+1), v(a(e)−a(d))=Y and a(2i)=v a(i) throughout [d,e].

Suppose instead u≠v, j≥25, H(a(e)−a(d))≤2F² and a(e)−a(d)≤Y.
[ProngBracket](A211384ProngBracket.lean) forces a(d)=FX, a(e)=Y(F+1)
and **u=v+1=KH=F+H+2**. [ProngInterior](A211384ProngInterior.lean)
puts every interior term within strictly less than K of an endpoint.

* [ProngPreceding](A211384ProngPreceding.lean) uses the term at
  e−4=(p+3)(j−1) to exclude prime j. [ProngCrowd](A211384ProngCrowd.lean)
  gives a(r)<K whenever 0<r<j and either r∣j or 3r≤j.
* For composite j+1, [ProngQuartic](A211384ProngQuartic.lean) gives
  descent to j+1, or (H,a(j+1)−F)=(1,3) or (2,4), or a(j+1)≤M(j+1)⁴.
  [ProngMirror](A211384ProngMirror.lean) uses both j−1 and j+2 at e−4.
  Combining the estimates, [ProngThreeSteps](A211384ProngThreeSteps.lean)
  proves **descent to j+1 or a(j−1)≤(a(j+2)−a(j−1))⁴**, including the
  exceptional pairs. Thus a bound on M(j)+M(j+1)+M(j+2) suffices.
* For prime j+1 let L=a(p+1)/a(j+1). [ProngMidpoint](A211384ProngMidpoint.lean)
  studies d+j/2. [ProngSplit](A211384ProngSplit.lean) leaves L=K, or
  L=K+1 with either K=H and a(j/2)∣K−2 or K=2H+1 and a(j/2)∣K−3.

The estimates leave the constant quotient case and large jumps open.

### A bound for changing quotients without a separate rise bound

Suppose p is a sufficiently large prime with a unit step at p²,
a(p²)−a(p(p−1))=X=a(p), and a(p²−1)=a(p−1)(XH+1).
Let p−1=qc and choose R≥1 with (2qR)^1601≤p. Write b=cp, e=c(p+1),
F=a(c) and Δ=a(e)−a(b). If **HΔ≤RF²**, then a(qi)=v a(i) for one
fixed v throughout [b,e], with v≥q, Fv dividing a(p−1) and vΔ=a(p−1).
For q=2, v also divides H+1. In particular, for R=q=2, this removes
the separate hypothesis Δ≤a(p−1) from the changing case for all
sufficiently large p. There is no effective cutoff here.

[ScaleShort](A211384ScaleShort.lean) and [ScaleShortGap](A211384ScaleShortGap.lean)
give an initial test when Δ is bounded. To remove that bound,
[ScaleMass](A211384ScaleMass.lean) proves that a decrease by d from b to e
requires d a(b)a(e) < a(p²−1)Δ. Since a(b)≥FX, the weighted bound gives
d<R and a(e)<RFX. [ScaleSteps](A211384ScaleSteps.lean) uses the growth
estimate on R disjoint subintervals. Each must consume at least one unit
of the quotient if the upper endpoint is this small.
[ScaleFlat](A211384ScaleFlat.lean) and [ScaleWeighted](A211384ScaleWeighted.lean)
combine the contradiction with divisibility at the endpoints.
The argument allows every number of prime factors at the interior steps.

### Individual greedy jumps in general intervals

Fix D≥0. For sufficiently large p, take Q,q≥1 with Q^1601≤p,
2≤b≤e<p², p²≤Q(b+1), p≤2QW. Put T=p^D a(p), A=a(qe) and
assume A−a(qb)≤min(T,a(b)). Neither p nor q needs to be prime.

[ScaleLocal](A211384ScaleLocal.lean) proves Q_q is nonincreasing
on [b,e]. At every strict drop by d at i, with G(i)=a(i)−a(i−1),

    d a(b)² < A G(i) ≤ A M(i).

[ScaleWindows](A211384ScaleWindows.lean) proves that at least one
of the following holds.

* The quotient is constant.
* Some strict drop at i satisfies A G(i)>T⁴.
* Every W consecutive steps in (b,e] contain a strict drop.

[ScaleBlocks](A211384ScaleBlocks.lean) treats small a(e) using the
interval growth estimate. [ScaleSpike](A211384ScaleSpike.lean)
treats large a(e). If Q_q(b)<p Q_q(e) and some block has no drop,
[ScalePointwise](A211384ScalePointwise.lean) gives a(b)>T² and
d T⁴<A G(i) at **every** strict drop.

In particular, A M(i)≤T⁴ throughout and A M(i)≤a(b)² on one W-step
block force constancy. Under these two bounds, take q≥2 and a prime t
with b<t<e and qt≥26. [ScaleDescent](A211384ScaleDescent.lean)
gives a smaller bad index at qt if

    Q_q(e) ≤ gcd(a(q(t−1)),a(qt−1))+1.

Indeed the increase from q(t−1) to qt is Q_q(e), and by
[ScaleWitness](A211384ScaleWitness.lean) all but the final step
costs at least the displayed gcd. When q≥3 is prime and q−1 divides
t−1, the weaker test Q_q(e)<2a(q) suffices.

[ScalePrimeStep](A211384ScalePrimeStep.lean) also gives a local test
without any asymptotic assumptions. For prime q≥3, t≥3 with q−1
dividing t−1 and qt≥26, the rise a(qt)−a(q(t−1))<2a(q) forces Bad(qt).
This rise is a positive multiple of a(q) and a(q−1)=a(q)−1 divides
the rise up to qt−1. For t prime the rise bound follows from
2≤b<t≤e, A−a(qb)≤a(b) and Q_q(b)<2a(q), with no caps on M(i).
These tests allow arbitrary factorizations at the intervening indices.
Proving sufficient upper bounds at those indices remains open.

### Kernel check for the changing quotient

Continue under C+X=a(p²), H(a(e)−a(d))≤2F² and a(e)−a(d)≤Y.
For **p≤2500001**, [ProngConclusion](A211384ProngConclusion.lean)
proves that the doubling quotient is constant on [d,e] and divides
gcd(K,H+1). In particular a coprime pair forces at least one of the
two rise bounds to fail. This is a test of one branch at p².

Indeed u≠v forces H Y>F², hence H≥9 for 26≤j≤2500000 by
[ProngNinth](A211384ProngNinth.lean). It also forces (K−1)H=F+2.
[ProngScan](A211384ProngScan.lean) and the [generated checks](prong211384.py)
verify K−1∤F+2 for every 35≤j≤1250000 using only a(j) and a(2j).
The five-million certificate excludes the remaining small squares.

### Where the doubling quotient can first fall to two

[ProngClimb](A211384ProngClimb.lean) proves 2a(n)≤3a(n−1) at
**every prime power n≥8**. At powers of two this follows by induction
since a(2m−1)>a(2m−2)≥2a(m−1) and a(2m)≤2a(m) if the bound fails.

Suppose p=2j+1 is prime, j≥2, p² bad, a(p²)=a(p)², and the
doubling quotients at pj and e=pj+j agree. [ProngStart](A211384ProngStart.lean)
gives 8≤n≤pj with 2e<3n for e≥315000000, and an interval [n,e] of
composites with doubling quotient two. At its start 3a(n−1)<2a(n)
and a(n) is M(n) or 2M(n). In particular n is no prime power.
By [ProngEntry](A211384ProngEntry.lean), odd n requires a proper
composite divisor whose term is divisible by three.
[ProngFall](A211384ProngFall.lean) excludes odd semiprimes.
At n=2r with r prime [ProngTwice](A211384ProngTwice.lean) gives
a(2r)/a(r) in {3,6}, a(4r)≤12a(r) and a(2r−2)≤4a(r−1).

[ScaleFall](A211384ScaleFall.lean) excludes n=2r for sufficiently
large r. More generally, for each fixed B, a sufficiently large drop
index n cannot be q^k r with q,r prime, k≥1 and q^k≤B. Indeed
a(2n)≤4M(n)≤4a(q^k)a(n/q) contradicts growth on scale 2q≥4.
[ScaleOrigin](A211384ScaleOrigin.lean) puts these restrictions together
in Lean 4.34.1. For every sufficiently large e with a(2e)=2a(e),
the final interval of quotient two begins at an index n with at
least three prime factors counted with multiplicity, at least two
distinct. The proof gives no explicit cutoff or bound on n itself.

### Counting and factoring drops to two

Call n a drop if Q₂(n)=2 and Q₂(n−1)>2, where Qₕ(d)=a(hd)/a(d).
[ScalePacking](A211384ScalePacking.lean) gives at most two drops in
[N,2N], and at most 2⌊log₂ N⌋ through N. At a sufficiently large drop,
for every fixed B, [ScaleCofactor](A211384ScaleCofactor.lean) finds a
prime q dividing n larger than the least prime factor p such that
the reduced fraction a(n/q)/a(n/p) has both numerator and denominator
above B. Its numerator has a prime power divisor above B.

For every prime h dividing n, write n=hd. Let T be the lcm over primes
q≠h dividing d of the reduced numerators of Qₕ(d/q)/Q_q(d/q).
[ScaleProngs](A211384ScaleProngs.lean) gives M(n)=T a(d), and at a drop
with n≥8, Qₕ(d) is T or 2T. For each fixed C,k and positive K,
[ScaleProngGrowth](A211384ScaleProngGrowth.lean) proves that at all
sufficiently large drops, simultaneously for every h and every u≥1
with (K+1)u≤Kh, one has C⌊h/u⌋ᵏQᵤ(d)<T. These bounds allow arbitrarily
many prime divisors of n.

### Direct descent at the start of the interval

Suppose r≥14 is prime and a(4r)=2a(2r) while the previous doubling
quotient exceeds two. If a(2r)=3a(r), [ProngThree](A211384ProngThree.lean)
forces **a bad index at 2r−1, 4r−1 or 4r**. The quotient at r−1 is
two, so the term at 2r−1 is exactly 2a(r−1)+1. The two increments
ending at 4r sum to at most three. If 4r is not bad the first increment
is one, and either 2r−1 or 4r−1 is divisible by three.

If 4r is below the least bad index, this forces a(2r)=6a(r).
If also a(2r−2)=4a(r−1), [ProngSixGap](A211384ProngSixGap.lean) gives
r≡1 modulo 3. The increments at 2r−1, 4r−1 and 4r must be (1,5,4)
with 2r−1 prime or (2,2,4). [ProngFinal](A211384ProngFinal.lean)
applies the restrictions to the start n of the interval at an exact
square with equal endpoint quotients and j≥14. Here p<n≤pj and
n=2r implies 4r<p². Other starting indices remain possible.

For any n≥8 where the doubling quotient falls from a value above two
to two, [ProngSharp](A211384ProngSharp.lean) shows that 3 divides M(n).
If the preceding quotient is at least four, then a(n)=M(n).
The other possibility a(n)=2M(n) requires a preceding quotient of
exactly three and M(n)≤a(n−1)<4M(n)/3. Indeed, greedy minimality
gives the lower bound and a(2n−2)<a(2n)=4M(n) gives the upper bound.

### Divisibility at a decrease of a quotient

Write Qₖ(n)=a(kn)/a(n) and a(n)=r M(n). Let C be the lcm over proper
divisors d of n of a(kd)/gcd(a(kd),M(n)). For n≥3 and k>0,
[DropCarry](A211384DropCarry.lean) proves that C divides r Qₖ(n)
and that every common divisor of the Qₖ(n/p) for primes p dividing n divides C.

If Qₖ falls by at least h>0 to v at n, [DropScale](A211384DropScale.lean)
gives h(r−1)<v, hence C≤v⌈v/h⌉. In particular, at a fall of Q₂ to 2,
C divides 4. If C does not divide 2, then C=4, r=2 and Q₂(n−1)=3.

For the same fall, [DropSource](A211384DropSource.lean) proves that
for each odd prime ℓ there is a prime p dividing n with ℓ∤Q₂(n/p)
and with the entire ℓ-part of a(2n) dividing a(n/p).
[DropSplit](A211384DropSplit.lean) shows that if ℓˢ divides Q₂(d)
for d dividing n and s>0, then n/p cannot divide d and ℓˢ still divides
a(n/p) after cancellation of gcd(a(n/p),a(d)). The supplying cofactor
can depend on ℓ.

### Testing a short final interval with nearby primes

Suppose a bad square has a(p²) = a(p)². Put j = (p−1)/2 ≥ 3,
b = pj, e = b+j, and Δ = a(e)−a(b). If the doubling quotients at
b and e agree, [ProngParity](A211384ProngParity.lean) shows that
every prime t = p+s with 2 ≤ s and s² < p satisfies either
t ≡ p modulo 3 or t ≡ 11 modulo 12. If the quotients differ,
[ProngSeparation](A211384ProngSeparation.lean) gives another test.
Two ordered intervals [kt,(k+1)(t−1)] of positive length in
[p(p−1),p²), with t > p prime and 4 dividing k for each, imply
Δ > 2a(j)² or Δ > a(p−1). The intervals may meet at an endpoint.

For the endpoint equations with q = (p+1)/2 prime, q ≥ 32,
[ProngQuarterStep](A211384ProngQuarterStep.lean) restricts the
doubling quotient and greedy multiplier at d = q(q−1). Assume
a(p−1) = (D+1)(D−2), a(p+1) = (D+1)(D−1), a(e) = (D−1)a(p−1)
and either D = a(q)+1 or D+1 = 3a(q). Then
(a(2d)/a(d), a(d)/M(d)) is (3,1). Only when D+1 = 3a(q)
can it also be (3,3) or (9,1).

For the more general short final interval a(p²)−a(p(p−1)) = a(p),
write H = scale p, K = a(2j)/a(j) and v = a(2e)/a(e).
If j ≥ 6, HΔ ≤ 2a(j)², Δ ≤ a(p−1) and the quotients differ,
[ProngAlignPower](A211384ProngAlignPower.lean) gives a single
n in (b,e] with H M(n) > a(j)². For every i(t−1) < n ≤ it with
both endpoints in [b,e], t is composite and M(t) ≥ K−2.
If t = r^(k+1) with r prime, then j < 3(r^k+2).
[ProngSimul](A211384ProngSimul.lean) also bounds the greedy multiplier
at every such t by v for a common choice of n.

### Counting crossings in the final block

Continue with a bad square, final width X, Δ≤Y, and different
doubling quotients at b and e. Inside any [2i(s−1),2is] contained
in [p(p−1),p²) for a prime s>p, consider intervals of positive
length [kt,(k+1)(t−1)] for primes t>p with k even. Count each t once.
[ProngPack](A211384ProngPack.lean) bounds the number by H for
disjoint intervals. [ProngOrderedPack](A211384ProngOrderedPack.lean)
gives the same bound if the left endpoints strictly increase with t.

For t≤2p, [ProngTotal](A211384ProngTotal.lean) bounds the total N
by (⌊p/L⌋+1)H+7L² for every integer L≥1, even with overlaps.
Equal differences of the two quotients at the ends of the
intervals force nesting. The [slope bound](A211384ProngSlopes.lean)
limits how many nested pairs can have a short gap between their primes.
[ProngCubic](A211384ProngCubic.lean) gives **N³≤125p²H²**.

[ProngFixed](A211384ProngFixed.lean) works directly with E=⌊p²/2⌋
for p≥100. If a prime s in [5p/4,4p/3] satisfies
p/40 ≤ E mod s ≤ p/20, the cubic bound applies to the count of all
primes t in [21p/20,11p/10] with p/5 ≤ E mod t ≤ 7p/20.
At an exact square this bounds N³ by 125p². Existence and counts
of primes in these regions are separate questions.

### An effective separation at exact prime pairs

Suppose p=2q−1 with p,q prime and q≥32, p² is bad and a(p²)=a(p)².
Write j=q−1, X=a(p), Y=X−1, F=a(j), E=a(q), K=Q₂(j), L=Q₂(q),
b=pj, e=b+j, u=Q₂(b), v=Q₂(e) and Δ=a(e)−a(b).
[ProngPairConclusion](A211384ProngPairConclusion.lean) proves that
one of the following holds, with no assumption on the factors of E.

* K is even, 2Δ=Y and Q₂ is constantly two on [b,e].
* u=v+1=F+3, K=L=E+2, a(b)=FX and a(e)=(F+1)Y.
* u=v+1=3F+3, K=9E=L+6, a(b)=3FX and a(e)=(3F+1)Y.
* Δ>Y and **E Y²≤73 Δ²**.

[ProngPairGrid](A211384ProngPairGrid.lean) and
[ProngPairClass](A211384ProngPairClass.lean) give the small-rise
classification. For the last case [ProngPairQuad](A211384ProngPairQuad.lean)
uses both endpoint divisibilities, and [ProngPairRoots](A211384ProngPairRoots.lean)
gives an integer h≥2 with E≤41h² and (2h−1)Y≤2Δ.

Even without primality of q, if j≥3, u≠v and Δ≤Y, a crossing
2b<kt<(k+1)(t−1)≤2b+2i with 4 dividing k and t>p prime forces
s=cp+1 composite whenever j=ci. [ProngFirstStep](A211384ProngFirstStep.lean)
also gives a(cp)<u(a(s)−a(cp))≤u M(s).

When 3 divides K and Δ>Y, the last alternative at these exact
prime pairs satisfies the additional inequality **E² Y³≤31878 Δ³**
by [ProngPairNormConclusion](A211384ProngPairNormConclusion.lean).
The [norm estimate](A211384ProngPairNorm.lean) uses the positive
integer gap in m²<mt+3t² in the branch K=L+3.

[ProngPairFamily](A211384ProngPairFamily.lean) gives numerical solutions
to a subset of the endpoint equations with arbitrarily large E, 3∤K,
Y<Δ and Δ²≤3EY². This shows the limitation of that system of equations
for improving the exponent of E. Realizing such data in the greedy
sequence would require additional conditions.

### Where the factors of a large jump enter

For x positive put m(i)=a(i)/gcd(a(i),x) and
s(i)=m(i)/(M(i)/gcd(M(i),x)). The quotient s(i) is integral and
divides a(i)/M(i). [JumpSource](A211384JumpSource.lean) proves

    lcm_{j|i, j<i} s(j)  |  M(i)/gcd(M(i),x)  |  ∏_{j|i, j<i} s(j).

With i=kd and x=a(d) the middle term is exactly the stride M(kd)/a(d).
[JumpBudget](A211384JumpBudget.lean) drops all j dividing d and all
j with a(j)=M(j) from the product. It also bounds the increase across
any block by summing x times the products. No uniform numerical bound
on these products has been established.

### Earlier divisors in the short half interval

Use the hypotheses of the prime-power half interval above. Put j=q−1,
b=pj, X=a(p), E=a(q), D=a(p+1)−X, Y=X−1, P=X+D and U=a(p−2).
If there is no smaller counterexample and a(b+j)<a(b)+a(j)X,
[JumpShort](A211384JumpShort.lean), `short_test`, gives the following
conditions in addition to D=E+1 or D+1=3E.

* Write B=a(kp)/X and V=a(k(p+1))/P for **each** k dividing j.
  Then B and V divide D−2, a(k) divides B and 3V, and B≤V.
  If W is the sum of the moduli from kp+1 through k(p+1), then
  BD≤W. If B<V, also BV≤(V−B)(D−2) and Xa(k)≤3W.
  See [JumpDivisor](A211384JumpDivisor.lean) and
  [JumpBudget](A211384JumpBudget.lean).
* For k=2, Z=a(2(p−1))/Y, t=(D−2)/B, [JumpNeighbors](A211384JumpNeighbors.lean)
  gives Z<B and Z divides ((B−Z)t+2)((B−Z)t+1).
* [JumpPrecursor](A211384JumpPrecursor.lean) uses
  p(p−1)−2=(p+1)(p−2) to force U/gcd(U,P)+D≤X.
* If D=E+1 then b−1=q(p−2) and the jump at b is 1 modulo E.
  [JumpEndpoint](A211384JumpEndpoint.lean) and [JumpLeft](A211384JumpLeft.lean)
  force U/gcd(U,E)+E+1≤Y, M(b)≥E+1 and a((p−1)j)≤(a(j)−1)Y.
  In particular if gcd(U,E)=1 and M(p−1)≤E, the small endpoint
  forces a smaller counterexample at b by `first_descent`.

These tests still permit the large half interval and some short ones.

### Intermediate divisors at a unit step

Suppose d > 2 divides n and d−1 divides n−1. Write Δ = a(d)−a(d−1).
If U a(n) = V a(d)ᵏ for positive V and k, [Carry](A211384ABCCarry.lean)
shows that U and VΔᵏ differ by at least a(d−1) unless d also gives a unit
step and a(n) = a(d)ᵏ. This requires no factorization assumption.

If a(n) = rˢ with r prime, write a(d) = rᵗ and a(d/minFac(d)) = rᵛ.
When d does not give a unit step, [DivisorPower](A211384ABCDivisorPower.lean)
proves Δᵏ ≥ r^(tk−s) + a(d−1) for k = ⌈s/t⌉. The largest proper divisor
controls the rounding modulus by [MaxDivisor](A211384ABCMaxDivisor.lean).
Combining the two, [ExponentStep](A211384ABCExponentStep.lean) gives
t < vk and t² < v(s+t). In particular if some m satisfies
a(n) ≤ a(d)ᵐ and a(d/minFac(d))ᵐ ≤ a(d), then d gives a unit step
and a(n) is a power of a(d) with exponent at most m. These files are
part of the [combined build](bridge434/README.md).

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

For an exact square a(p²)=X², [TightExact](A211384TightExact.lean)
forces a(it)/a(t)=a(i(t−1))/a(t−1) divisible by a(i) for a prime
t>p with p(p−1)≤i(t−1)<it<p². If i=j², [TightPacking](A211384TightPacking.lean)
also gives a factor of j in the lower bound when a(j²)/a(j)
is prime and coprime to a(j) and there are more than
(j−1)τ(a(j²)) such primes in the interval.

Still assuming a(p²)=X², put p−1=2c and take a prime t in (cp,cp+c].
For c≥23940, [TightTail](A211384TightTail.lean) gives a(cp+c)−a(t)>c¹²
and some n in (t,cp+c] where the lcm of a(d) over proper divisors d
of n exceeds c¹¹. If t ≡ 325661 mod 338580,
[TightResidual](A211384TightResidual.lean) gives 552515043·a(c)≤a(p−1).
Taking p−1=361c instead, at least 109 primes in (cp,cp+c] imply
1206577273·a(c)≤a(p−1).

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

## Unit steps at prime squares with unrestricted terms

For p prime and p ≥ 5 write X = a(p), Y = X−1, A = a(p²) and B = a(p²−1).
At a unit step, A = X(YH+1) and B = Y(XH+1) with H ≥ 1. Put V = XH+1.

- [FreeResidue](A211384FreeResidue.lean) gives 6 ∣ Y, 216 ∣ B and
  H+2 ≡ X modulo 216/gcd(216,Y). Either X ≡ 1 modulo 54 or H ≡ 2 modulo 3.
- [FreeSemi](A211384FreeSemi.lean) proves V has at least three prime factors
  counted with multiplicity. For every prime-square unit step with p ≥ 5,
  let q = (p+1)/2, E = a(q), F = a(q−1) and choose M with a(p+1) ≤ X+MF.
  [FreeCommon](A211384FreeCommon.lean) splits V at U = gcd(V,a(p+1)).
  Writing W = V/U gives both X ≤ (M+1)²U(U−1)²gcd(E,F) and
  X < W²(W+1)M²(E−F). These bounds allow large U and W simultaneously.
  [SplitEarlier](A211384SplitEarlier.lean) and [SplitHalf](A211384SplitHalf.lean)
  give X ≤ 20D²U³ and, if H ≥ 2, X ≤ 20D²W³. Here D is the lcm of
  a(2q/r) for odd primes r dividing q, with a(q/2) included if q is even.
  If V=ℓr with r prime, [FreeGeneral](A211384FreeGeneral.lean) separates
  the cases according to where r occurs. When q ≥ 5 is prime,
  [FreeLargest](A211384FreeLargest.lean) gives a(q) ≤ 4ℓ(ℓ−1) and
  X ≤ 16ℓ(ℓ−1)², with no assumption of minimality.
  More generally, for q prime, Y=KF and V=rᵉt, where r is a prime outside
  XY, r∤t and 1≤e≤6, [LowSharp](A211384LowSharp.lean) gives either
  r∣gcd(E,H(K−1)−1) with V≤(H(K−1)−1)⁶t, or r∤E and E∣Kt.
- Suppose p=2q−1 and q≥5 are both prime. Write Y=a(p−1), X=Y+1=a(p),
  F=a(q−1), E=F+1=a(q) and V=a(p²−1)/Y.
  [SplitOdd](A211384SplitOdd.lean) excludes V=2ᵉ even without a unit step.
  For V=XH+1=rᵉ with r prime, [SplitParity](A211384SplitParity.lean)
  gives 2∣H. Suppose also 0<H and 33H≤F. Then r∣E.
  Indeed, if r∤E then Y=tEF and some u∣V satisfies 3(u−1)=tF.
  [SplitCarry](A211384SplitCarry.lean) restricts (t,H) to (5,5), (6,2)
  or (9,1), and [SplitPower](A211384SplitPower.lean) excludes all three.
  By [SplitPair](A211384SplitPair.lean), E cannot be a prime power.
  Otherwise E=rᶠ, and [SplitOrder](A211384SplitOrder.lean) gives
  H+1=r^(e mod f) and (r−1)∣⌊e/f⌋. Thus e>(r−1)f, contradicting V<E⁴
  since r≥5. More generally write E=srᶠ with r∤s and K=Y/F.
  [SplitScale](A211384SplitScale.lean) and [SplitFinal](A211384SplitFinal.lean)
  force f>0, s>1, s∣K and F≤4s³(H+1).
- For the same prime pairs, drop the prime-power hypothesis on V=XH+1
  and take H>0. Put g=gcd(E,V). If F≥36g³H, then
  [SplitBound](A211384SplitBound.lean) proves
  H≤(g+1)(g+2), H∣Y, HEF∣gY and 4(H+1)EF≤HY≤9H²gEF.
  Write E=gs, Y=stF and a(p+1)=s(tF+d). Reducing modulo tF+d
  and using the small size of d gives Hd²+gt(H+1)=dtH in
  [SplitGcd](A211384SplitGcd.lean). In particular H∣t since gcd(H,g)=1.
  For g=1 and F≥33H, [SplitCases](A211384SplitCases.lean) leaves
  exactly the following necessary alternatives.

  | H | Y | V |
  | --- | --- | --- |
  | 1 | 9EF | (3F+1)(3F+2) |
  | 2 | 6EF | 3(2F+1)² |
  | 5 | 5EF | (5F+2)(5F+3) |

- [ResidueCRT](A211384ResidueCRT.lean) computes the shared divisor
  gcd(XY,(YH+1)(XH+1)) = gcd(XY,H+X+Y).
  [ResidueLift](A211384ResidueLift.lean) uses a third power of Y to constrain
  the cofactor remaining after removal of Xᵏ.
- If A divides X⁴, [ResidueFourth](A211384ResidueFourth.lean) gives
  A ∈ {X²,X³,X⁴} and 9 ∣ Y. If A divides X⁵ and 9 ∤ Y, the descent in
  [ResidueFifth](A211384ResidueFifth.lean) and [ResiduePair](A211384ResiduePair.lean)
  gives X = ts and A = t⁵s with t,s coprime and s ≡ t modulo 72.
  [ResidueQuartic](A211384ResidueQuartic.lean) finds a divisor G of Y
  with G⁴ > X whose odd prime factors are 1 modulo 4.
  [ResiduePell](A211384ResiduePell.lean) yields 144A < X³ or 36X³ < A.
- [FreeJump](A211384FreeJump.lean) and [FreeSparse](A211384FreeSparse.lean)
  give necessary tests using earlier terms and selected rounding steps.
- [Reverse](A211384Reverse.lean) and [FourBoxes](A211384FourBoxes.lean)
  exclude A = X² given four suitable primes and an earlier growth inequality.
  [ExactCover](A211384ExactCover.lean) obtains strict growth directly
  from four reversed crossings, using a(2t) ≥ 3a(t) at odd primes t.
  [ExactLattice](A211384ExactLattice.lean) and [ExactShort](A211384ExactShort.lean)
  constrain the earlier terms at jp and jp+1 when j divides p−1.

For primes p+1=2q with a(p²)=a(p)², [ExactThree](A211384ExactThree.lean)
excludes a(p)+1=2a(q) unconditionally. In particular K=a(p−1)/a(q−1)
is at least 3. If a(p)+1=kr for a prime r then r ≤ 16k², without a
minimality hypothesis. The proof derives a prime in (n,3n/2) for
n ≥ 210000000 in [ChebPrime](A211384ChebPrime.lean) using the
[classical factorial quotient](A211384ChebFloor.lean) and
[Stirling estimates](A211384ChebWeight.lean). This forces
a(jn) ≥ (j+1)a(n) for every j ≥ 3. Set n=q(q−1) and j=4 to contradict
the proposed equality. The finite strictness theorem covers smaller p.

## Excluding exact squares for sufficiently large primes

[BoxStrict](A211384BoxStrict.lean), `A211384Vaughan.prime_square_strict`,
proves a(p)² < a(p²) for every sufficiently large prime p, without a
unit-step or prime-power assumption. In particular the set of prime
exceptions is finite. A separate effective argument gives an upper cutoff.

[BoxExplicit](A211384BoxExplicit.lean), `A211384Effective.prime_square`,
proves the strict inequality for **every prime p ≥ 10^3600**. More
generally, `growth` shows that for any p in this range either
a(2p)² < a(p²) or a(2p) < a(p²) − a(p(p−1)). The proof uses
[explicit estimates](A211384BoxEffective.lean), a [dense interval](A211384BoxEffectiveBand.lean)
and a [cover by short intervals](A211384BoxEffectiveIntervals.lean).
The [sharper cutoff](A211384TightCutoff.lean), `A211384Tight.prime_square`,
now gives **a(p)² < a(p²) for every prime p ≥ 10^96**.
It uses [discrete first differences](A211384TightDifference.lean) to
bound [reciprocal phases](A211384TightExponential.lean). The proof uses
[real frequencies](A211384TightAtReal.lean), [harmonic sums](A211384TightMoments.lean),
a [Fourier polynomial](A211384TightKernel.lean), a
[bilinear estimate](A211384TightBilinear.lean), [Vaughan's identity](A211384TightWave.lean)
and a [Chebyshev estimate](A211384TightCheb.lean) on (bp,5bp/4] to obtain
[prime witnesses](A211384TightBand.lean) for a [narrower cover](A211384TightCover.lean).
Combined with the finite proof, the odd primes still to check for
equality satisfy 7500000 < p < 10^96.

The [prime-box argument](A211384PrimeBoxes.md) uses cancellation in
weighted sums over primes with phase hp²/t. The Lean proof combines
the prime number theorem, Vaughan's identity, estimates for reciprocal
phases and a trigonometric polynomial that selects the required primes.
[BoxSequence](A211384BoxSequence.lean) turns the prime estimates into
a strict inequality using the divisibility and monotonicity of a.

For each fixed nonnegative integer D, [BoxConclusion](A211384BoxConclusion.lean)
proves that at all sufficiently large prime-square unit steps either
A − a(p(p−1)) ≥ X² or that difference is X and A > (pᴰX)², H > p^(2D).
[ShiftQuotient](A211384ShiftQuotient.lean) gives related estimates for
the intervals from cp to c(p+1), where c = (p±1)/q and q^1601 ≤ p.
[ShiftMargin](A211384ShiftMargin.lean) treats q dividing p−1 with
q^401 ≤ p. [BoxHalfStep](A211384BoxHalfStep.lean) bounds the
multiplier at p−1 up to two explicit cases when (p+1)/2 is prime.
[BoxProducts](A211384BoxProducts.lean) bounds products of earlier
terms at reciprocal scales using primes in arithmetic progressions.

[BoxDensity](A211384BoxDensity.lean) gives relative lower density zero
among primes for unit steps satisfying A ≤ f(p)X², for a positive
nondecreasing integral cap f eventually bounded by p^α with α < 1/4.
[BoxScales](A211384BoxScales.lean) separates possible dense clusters.
Neither conclusion implies finiteness.

[BoxWindows](A211384BoxWindows.lean) also proves that, for each integer
d ≥ 2, there are arbitrarily large N with an integer t > 1 satisfying
⌊log₂ t⌋ᵈ ≥ ⌊log₂ N⌋^(d−1) and t a(tN)² < a(N²). Throughout the entire
interval N ≤ m ≤ tN this gives t a(m)² < a(m²), including composite m.

For fixed β > 1, ε > 0 and natural D, [WideLocal](A211384WideLocal.lean)
gives a necessary condition for a(p²)−a(p(p−1)) ≤ a(p)ᴰ for every
sufficiently large integer p. Write L(i) = log a(i) and
b = ⌊p²/2⌋−⌊p/4⌋. Then 2L(b) < (1+ε)L(p²) or some i with p ≤ i ≤ p²/2
satisfies L(2i) < β L(i). The proof uses an [averaging argument](A211384WideRough.lean),
a [bound on the rounding cost](A211384WideDouble.lean) and
[comparison at doubled indices](A211384WideWindow.lean).
These theorems use the [combined build](bridge434/README.md).

[WideBand](A211384WideBand.lean) places the second alternative above
in p²/2ᵏ ≤ i ≤ p²/2 for a fixed k depending on the parameters.
The effective [WidePower](A211384WidePower.lean) result for p ≥ 2^147
gives a(p²) ≤ (a(⌊p²/2⌋)+1)(a(p²)−a(p(p−1))) or some positive y with
y^300 < p^599 and a(b)² < a(p²)a(y)^600. It uses a
[sieve](A211384WideSearch.lean) giving an integer t in every interval
(i,i+w] with w ≥ 2^145 such that q^290 > w for each prime divisor q of t.

The [second difference estimate](A211384WideCurvature.lean) and
[simultaneous sieve](A211384WideTripleSearch.lean) give a different test
for every p ≥ 2^1330. Put h=⌊p²/2⌋, b=h−⌊p/4⌋, W=a(p²)−a(p(p−1)).
By [TripleWidth](A211384WideTripleWidth.lean) there are positive integers
u,y with b+2 ≤ 6u < h and y^1400 < p^2799 such that at least one holds.

* a(b) ≤ 4a(y)^2800 W.
* a(p²) ≤ 2W a(h)².
* a(b)³a(u) ≤ 12a(p²)a(y)^8400 a(3u)a(2u).

A second choice of [indices](A211384WideStagger.lean) with
[a bound at the quarter index](A211384WideStaggerBlock.lean) yields
[StaggerWidth](A211384WideStaggerWidth.lean). For p≥2^1330 there are
positive u,v,y with b≤2u−2, 2u+1≤h, 2u=3v+1, y^1400<p^2799.
Write x=a(2u−2) and A=a(p²). At least one of the following holds.

* x ≤ 4a(v)a(y)^2800 W.
* A ≤ (a(2u−1)+1)W.
* x³ ≤ 12A a(v)a(u)a(y)^8400.
* a(2u+1) ≤ x+W, x² ≤ AW and A ≤ (x+1)²W. In this case at least one of
  a(u−1)≤W, a(2u)≤(a(u)+1)W and a(u−1)²<a(2u)a(y)^2800 also holds.

Using the [quadratic identity](A211384WideTwist.lean) and
[its equality case](A211384WideTangent.lean),
[TwistWidth](A211384WideTwistWidth.lean) and [WideABC](A211384WideABC.lean)
give the same three alternatives for sufficiently large p with the
second strengthened to A ≤ (a(h)+1)W, A=a(p²), subject to two exceptions.

* A^499 < rad(A)^1000 W^4100.
* For some u as above, both A(A−a(12u−4)) and A(A−a(12u−2)) are squares.

[WideOdd](A211384WideOdd.lean) removes both exceptions if W ≤ X,
A=Xᵐ, X squarefree and m odd with m ≥ 11.

Suppose W=X and A=Xᵐ with m≥11. For j dividing p−1 and 1≤t≤j put
x=a(pj) and y=a(pj+t). For all sufficiently large p,
[Endpoint](A211384WideEndpoint.lean) and [EndpointGap](A211384WideEndpointGap.lean)
give one of the following.

* There is a positive u with xu=A−X, yu<A and (y−x)u<X.
* Some K>X satisfies x²K < (y−x)²A and A^499 < X^1000 K^4100.

At a unit step with p prime and j=t=(p−1)/2, [Linear](A211384WideLinear.lean)
and [LinearPower](A211384WideLinearPower.lean) strengthen the first alternative.
Here 2≤u, u divides m, a(j)u divides X−1, and a(2n)=u a(n) throughout
pj ≤ n ≤ pj+j. A prime in (pj,pj+j] forces 3 to divide u.

For a unit step at p² with prime p≥15, W=X² and A=X^(2e), e≥11,
write j=(p−1)/2, x=a(pj), y=a(pj+j), u=a(p(p−1))/x,
v=a(p²−1)/y. Assume v<u and put R=max(W,(y−x)(u−v)).
If no mA with 1≤m≤4R is at positive distance at most 4R² from
a positive square, [Arc](A211384WideArc.lean) and [ArcTop](A211384WideArcTop.lean)
give a positive Q dividing 2e with Qx+2X=Qy+2=2Xᵉ.
[ArcCurve](A211384WideArcCurve.lean) then gives, for every pj≤n≤pj+j,
an E in [1,X] satisfying Q a(n)+2E=2Xᵉ and a(2n)+E²=A.
[ArcOrder](A211384ABCArcOrder.lean) tests consecutive exponents.
For b dividing a(d) and d dividing pj, if gcd(b,2X)=1 then the order
of X modulo b divides e−1. For odd b dividing a(d) and d dividing
pj+j, the order divides e.

[WidthAlternative](A211384WideWidthAlternative.lean) extends this analysis
to W<X³ when X² divides A and rad(A)^1000 W^4100 ≤ A^499.
For sufficiently large p and every j dividing p−1 with x=a(pj)≥W,
put y=a((p+1)j). Either the endpoint quotients agree, or there is
K>W with x²K < (y−x)²A and A^499 < rad(A)^1000 K^4100, or W=X²
and the positive-distance square test above fails to find a square.
The proof uses [Tilt](A211384WideTilt.lean) and [WidthLimit](A211384WideWidthLimit.lean).

[ArcResult](A211384WideArcResult.lean) specializes to j=(p−1)/2
and A=X^(2e), e≥14. In the equal-quotient case u divides
2e·((W−1)/(X−1)). In the W=X² exception it proves the arc relations
and a [second descent](A211384WideArcDescent.lean) using [TiltGap](A211384WideTiltGap.lean)
for every c≥2 dividing j. For odd k with k²<p, put D=X−a(p−k) and
F=a(p+k)−X. [ArcPair](A211384WideArcPair.lean) and
[ArcOffset](A211384WideArcOffset.lean) give X<2(Dᵉ+Fᵉ)+D.

[Grid](A211384WideGrid.lean) and [GridSquare](A211384WideGridSquare.lean)
test W=X with no power assumption. For 1≤d≤p−1 put M=p²−1 and
t=⌊M/d⌋. Then A mod a(t) lies in [1,X] and equals A−a(M−(M mod t)),
where the inner subtraction removes the remainder of M modulo t.
The order of these residues agrees with the order of M mod t.
There is a corresponding test on the half interval for an exact arc.
In that case [ArcLift](A211384WideArcLift.lean) shows that every odd prime
r dividing Q a(n) and coprime to X occurs to exactly the same power
in Q a(n) and a(2n) throughout the half interval.

For sufficiently large p with W≤Xᴰ, A=Xᵉ, write I=[p²−p,p²).
If e≥4(Dp+D+2), D≥1, [JointBudget](A211384WideJointBudget.lean)
forces a product greater than A^(p/2) from the rounding multipliers
at divisors with just one multiple in I. This uses [radicals](A211384WideJointRad.lean),
the [primes of multiplicity one](A211384WideJointMass.lean) in the
product over I, and their [earliest divisor indices](A211384WideJointOrigin.lean).

For e≥4(log p+2D+4), [LateSquare](A211384WideLateSquare.lean) obtains
the same lower bound counting each term separately. For each i in I
take all primes of multiplicity one in a(i) absent from a(d) at every
divisor d≤p of i. [LateCharge](A211384WideLateCharge.lean) places their
origin at divisors larger than p, after [counting](A211384WideEarlyCount.lean)
the contributions of smaller divisors.

If e≥5D+7, [PrimeBudget](A211384WidePrimeBudget.lean) instead uses
[prime factors of the binomial coefficient](A211384WidePrimePopulation.lean)
C(p²−1,p). For any fixed ε>0, at least (1/2−ε)p distinct primes q>p
have a multiple qt in I for all sufficiently large p. For each of these,
the product in a(qt) of the selected primes exceeds √A.
[PrimeCharge](A211384WidePrimeCharge.lean) places them in rounding
multipliers at qj for j dividing t.

For any subset S of those multiples, [PrimeSources](A211384WidePrimeSources.lean)
gives each term its own prime r of multiplicity one. This r exceeds u,
does not divide Z, and divides no other selected term, provided Z>0
and (4ᵘZ W^(|S|−1))²≤A. With e≥9D+13, [PrimeAlternatives](A211384WidePrimeAlternatives.lean)
gives at least (1/2−ε)p positions qt with both (q−1)t and qt in I.
For each, either a(q)≥A/W or a(q)²<A. In the latter case, the product
of primes of multiplicity one arising at qj with j>1 dividing t
exceeds A^(1/4). For W≤X and e≥22, [BandTail](A211384WidePrimeBandTail.lean)
forces this second case for at least δp/log(Kp) primes q in (2p,Kp],
for every fixed integer K≥3 and some δ>0 depending on K.

Still with W≤X and e≥22, [Deep](A211384WidePrimeDeep.lean)
and [Lcm](A211384WidePrimeLcm.lean) group many divisor indices
into one common multiple. [Smooth](A211384WidePrimeSmooth.lean)
and [Thin](A211384WidePrimeThin.lean) control its average logarithm.
For every ε>0, [Far](A211384WidePrimeFar.lean) and
[Distance](A211384WidePrimeDistance.lean) give a fixed J>0 such that
for every R>1 with R^J≤p, at least (1/2−ε)p of the final p indices n
have a product exceeding A^(1/4) of primes dividing a(n) exactly once
and missing every a(d) for d∣n, d≤pR.

[Radical](A211384WidePrimeRadical.lean) treats
rad(A)^1000 X^500 W^1000 ≤ A^123, including A=Xᵉ with e≥21 and W≤X.
Under this inequality, for each ε>0 there is a fixed J>0 so that for all
large p, 1<R, R^J≤p and 4+2 log p≤εL, at least (1/2−ε)p−1 distinct
indices d in (pR,p²−1) have a multiple in [p(p−1),p²) and satisfy
round(d)^(4L)>a(p(p−1)). See [Peak](A211384WidePrimePeak.lean),
[Peaks](A211384WidePrimePeaks.lean) and [Barrier](A211384WidePrimeBarrier.lean).
If this count falls short and X^300 W^212≤A, [Eight](A211384WidePrimeEight.lean)
gives M^128>A for the product M of primes dividing A with multiplicity
at most eight and absent from X.

For fixed positive C and fixed T, suppose p is large, p ≤ Cn and
a(p²) ≤ H X² with H ≤ pᵀ. By [BoxTransverse](A211384BoxTransverse.lean),
a set S of primes q in [n,p) with gcd(X,a(q)a(q−1)) ≤ G satisfies
|S| a(n) ≤ GHX. If p/2 ≤ m ≤ 2p/3, [BoxLargest](A211384BoxLargest.lean)
gives p a(m) R < 96 H X² log p for every prime divisor R of X.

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

For any sufficiently large composite unit step n, let Pⱼ be the product
of the distinct prime factors of a(n)a(n−1) outside a(minFac(n)) with
multiplicity at most j in the product. [CompositeMass](A211384CompositeMass.lean)
gives a(n) < P₃⁷. If n has at least three prime factors counted with
multiplicity, it gives a(n) < P₂¹¹. The excluded term here is just
a(minFac(n)), so the result at n=p² allows primes dividing a(p−1).

For sufficiently large primes p, set X=a(p), Y=X−1. At a unit step
n=pᵏ with k≥3, or at n=pq for p<q≤Qp prime with p−1 dividing q−1
and Q^1601≤q, write A=a(n), B=A−1. Suppose the product of the distinct
primes outside XY with exponent 1, 2 or 3 in AB has 1000th power ≤A.
[CompositeOptions](A211384CompositeOptions.lean) gives A^99<X^300
and A=Xi⁴u, B=Yj⁴v, (uv)^40<X. Thus k=3 for prime powers.
If A/X and B/Y are both squares then A=X(4Y+1)² and B=Y(4Y+3)².
In the mixed case with both squares, either q=2p−1 with a(q)=4Y+1
or a(q)=X(4Y+1). See [Fourth](A211384CompositeFourth.lean),
[Square](A211384CompositeSquare.lean) and [Factors](A211384CompositeFactors.lean).

In the large mixed case write q−1=m(p−1) and F=4Y+1.
[Cross](A211384CompositeCross.lean) gives a(mp)=X(F+r) with r>0
and either r=4 or F+r≤3(r+1)². For q=2p−1 the large option is impossible
and [Twice](A211384CompositeTwice.lean) forces a(2(p−1))=4Y and a(2p)=6X.

In the large option, [PellGap](A211384CompositePellGap.lean) and
[Cofactor](A211384CompositeCofactor.lean) show mp+1 is composite
and X≤16(a(mp+1)−a(mp))³. A [descent](A211384CompositeDescent.lean)
and [elimination](A211384CompositeReduced.lean) give the stronger
[bound](A211384CompositeStrong.lean) Y³≤10²⁴(a(mp+1)−a(mp))⁴.
The next [quadratic](A211384CompositeQuadratic.lean) has a
[nonzero remainder](A211384CompositeResidual.lean) by reduction modulo 13.
A [bound on that remainder](A211384CompositeNinth.lean) gives
[NinthJump](A211384CompositeNinthJump.lean), Y⁷≤10^326(a(mp+1)−a(mp))⁹.

For this same large option, [CrossOrder](A211384CompositeCrossOrder.lean)
and [CrossPair](A211384CompositeCrossPair.lean) give
a(p(q−1))=cX a(q−1), a((p−1)q)=dY a(q) with 1≤d<c≤3.

For 2≤m≤p, [LongGap](A211384CompositeLongGap.lean) and
[LongJump](A211384CompositeLongJump.lean) also bound the total
increase from q to q+m. For each fixed integer D and large p,
[LongInterval](A211384CompositeLongInterval.lean) forces some
composite i in (q,q+m] with a(i)−a(i−1)>p^D X.

For a unit step at pq with A=X(4Y+1)² and p,q prime,
[CompositeBefore](A211384CompositeBefore.lean) gives
Y³≤12(a(q+1)−a(q))² if q=3p−2, p≥769 and a(q)=X(4Y+1).
For q=2p−1, p≥3 and a(2p)=6X,
[CompositeSmallNext](A211384CompositeSmallNext.lean) gives
X≤30(a(2p+1)−a(2p))³.

At n=p³ retain the same multiplicity hypothesis, without requiring
either quotient to be a square. If Φ=p²+p+1 gives a unit step
(in particular if Φ is prime), [PhiFactor](A211384ABCPhiFactor.lean)
proves B=Y a(Φ) and A=Y a(Φ−1)+X. Writing a(Φ−1)=XZ, the cofactor
of a(Φ) in B equals tX−1. For t>1, [PhiSplit](A211384ABCPhiSplit.lean)
factors (t−1)B/Y into two linear forms. Their [size](A211384ABCPhiSize.lean)
and [determinant](A211384ABCPhiDet.lean) force Z+1=tY, impossible
modulo three. With g=gcd(Y,Z), [PhiWindow](A211384ABCPhiWindow.lean)
then gives either A−a(p³−p)=X or g·(a(Φ−1)−a(p²))>a(Φ−1).

More generally set D=a(Φ)−a(Φ−1) and b=B/a(Φ). For D^1000≤X,
[PhiSmall](A211384ABCPhiSmall.lean) gives two alternatives.

* Db=Y, D divides Z and A=b a(Φ−1)+X.
* Db=4Y+3, 3 divides D, Z=(4Y−1)D and both quotients are squares
  with A=X(4Y+1)² and B=Y(4Y+3)².

The proof uses [linear factors](A211384ABCPhiShift.lean) with
[small coefficients](A211384ABCPhiRatio.lean). In the second case
t=(Db+1)/X satisfies (2Db−t)²+4t=4A/X+t². The
[quadratic estimate](A211384ABCPhiQuad.lean) forces t=4, giving the
[classification](A211384ABCPhiCases.lean).

If the width A−a(p³−p) equals X, [PhiLower](A211384ABCPhiLower.lean)
forces (a(p²)−a(p²−1))^33 > X^32 under the multiplicity hypothesis,
with no condition on D. It uses [propagation](A211384ABCPhiCarry.lean)
of an increment to a multiple and the [cubic specialization](A211384ABCPhiGap.lean).
The other possibility a(p³)=X a(p²) would imply X² divides a(p³),
contradicting the radical bounds.

At the opposite endpoint, if a(p²)−a(p²−1)=X, [PhiFull](A211384ABCPhiFull.lean)
gives a(p²)=X(4Y+1), a(p²−1)=4XY, A=X(4Y+1)² and B=Y(4Y+3)².
The two successive quotients are both 1 modulo Y, so the [determinant
estimate](A211384ABCPhiParallel.lean) forces them equal. The resulting
[quadratic identity](A211384ABCPhiMaximum.lean) fixes the coefficient.
This endpoint cannot occur when D=1, since that would force Z=16Y+8
and both Y and Z are divisible by three.

If also D^1000≤X at the maximal jump, [PhiUpper](A211384ABCPhiUpper.lean)
forces 3∣D and q=(p+1)/2 composite. More precisely,
[PhiGcd](A211384ABCPhiGcd.lean) gives a(p+1)∣8DX.
For every N>0 with a(p+1)∣NX, [PhiAdjacent](A211384ABCPhiAdjacent.lean)
and [PhiHalf](A211384ABCPhiHalf.lean) give X≤2N³ W², where
W=[gapModulus](A211384ABCPellGapModulus.lean) at q. Here W is the lcm
over primes r dividing q of a(q/r) for r=2 and a(2q/r) otherwise.

[PhiThree](A211384ABCPhiThree.lean) then gives a(p³−p)=4XYv.
Either Z=8D(2Y+1) with v=2Y+1 or 4Y+2, or D=3 with v=4Y−1
and Z=3(4Y−1). In this last case [PhiDouble](A211384ABCPhiDouble.lean)
forces a(2p)=2a(p+1)=3X and a(2(p−1))=2Y. Consequently
[PhiResidue](A211384ABCPhiResidue.lean) forces p≡11 mod 24 and 16∣X.

For unrestricted unit steps at p² the following results use both
B+1 = A and (YH+1)+H = XH+1. Let N be the product of all distinct
primes dividing AB that do not divide XY.

- [ABCFresh](A211384ABCFresh.lean) proves A < N⁸ for H ≥ 2 when
  log X exceeds both the effective threshold at η = 1/100 and 110 log 2.
  [ABCOutside](A211384ABCOutside.lean) identifies log N with the difference
  of the two log radicals and combines the result with the residue test.
- [ABCSix](A211384ABCSix.lean), `eventually_six`, gives a dichotomy
  for all sufficiently large primes with a unit step at p². Either
  X ≡ 1 modulo 54 and A = X², or some prime dividing N has exponent
  between one and six in AB. If every exponent were at least seven,
  N⁶ rad((YH+1)(XH+1)) would be at most (YH+1)(XH+1), contradicting
  the two abc estimates. A prime of low multiplicity is still allowed.

For the sharper results write Mₖ for the product of primes dividing AB
but not XY whose exponent in AB is at most k. The [combined Lean
development](bridge434/README.md) uses a single sequence definition for
the analytic and abc results. At sufficiently large prime-square unit steps

* [ABCWindow](A211384ABCWindow.lean) and [BridgeWindow](bridge434/A211384BridgeWindow.lean)
  give A < M₆⁴⁵. If A ≥ M₅¹⁰⁰⁰ then X³² < H¹⁰⁰ < X³⁵. The radical
  of the gcd of XY and (YH+1)(XH+1) exceeds X^(64/100).
* [ABCResidual](A211384ABCResidual.lean) and [SixthSplit](A211384SixthSplit.lean)
  then yield D(YH+1) = (H−1)JC⁶ and D(XH+1) = (H+1)KF⁶ for positive
  integers D,J,K,C,F with D ≤ JK and (JK)¹⁰ < H.
  [SixthTwist](A211384SixthTwist.lean) excludes square JK and cube J²K.
  [SixthInterval](A211384SixthInterval.lean) bounds the number of
  possible X with T < H ≤ 2T by (8192T)^(1/4) for T ≥ 3456.
* [ABCRange](A211384ABCRange.lean) gives A < M₂²⁵ if H⁸ ≤ X.
  [ABCWindow](A211384ABCWindow.lean) gives A < M₂¹²⁰ if X²¹ ≤ A⁵.
  The existence of low-multiplicity primes is compatible with the recurrence
  unless one can exclude their sources in the earlier rounding steps.

[BridgeCubic](bridge434/A211384BridgeCubic.lean) gives a direct test.
If A ≥ M₅²⁰⁰⁰⁰, positive integers u, v ≤ m with m¹⁰⁰ ≤ H satisfy
|2vX − uH³| > mH². The proof uses a new abc triple after canceling
the quadratic coefficient in a cubic polynomial.
[SixthNorm](A211384SixthNorm.lean) and [SixthShort](A211384SixthShort.lean)
give separate restrictions on linear combinations of C², CF and F².

For the same exceptional inequality A ≥ M₅²⁰⁰⁰⁰,
[BridgeEarly](bridge434/A211384BridgeEarly.lean) gives
332 log X < 1000 log H and 999 log H < 334 log X. If u² divides XY
and v² divides H, then (uv)²⁰⁰ < H. This applies in particular to u²
dividing a(d) at any divisor d of p−1. By [SixthCompare](A211384SixthCompare.lean),
two such exceptional primes with the same multiplier must coincide.
The comparison allows different twists for the two primes.
[SixthRays](A211384SixthRays.lean) shows that two distinct sufficiently
large multipliers have ratio with arbitrarily large reduced numerator
when the larger multiplier is in the numerator. For each fixed pair
of positive integers m,n, [SixthShiftLoss](A211384SixthShiftLoss.lean)
bounds the product of the radicals of mH−n and mH+n below by H^1.97
for all sufficiently large such H.

The [two-sided estimate](A211384ABCBilateral.lean) under A ≥ M₅²⁰⁰⁰⁰
forces a product > H^(46/100) **on each side** of the step. Each product
uses distinct primes outside XY occurring exactly six times in AB.
[BridgeBilateral](bridge434/A211384BridgeBilateral.lean) locates two
different such primes r and s dividing YH+1 and XH+1 respectively.
They can simultaneously exceed n and avoid any positive Z with
(4ⁿZ)¹⁰⁰ ≤ H⁴⁶. It also locates the first rounding step contributing s.
[BridgeRecord](bridge434/A211384BridgeRecord.lean) accounts for all six
copies along one divisibility chain in the divisors of p²−1. Writing
e(d) for the valuation at s of the rounding multiplier, the selected
divisors d have e(d)>0 with sum 6 and (s^e(d)−1) modulus(d) ≤ a(d−1).
Each is at least twice the preceding one.

[BridgeShifts](bridge434/A211384BridgeShifts.lean) proves that for every
fixed pair of distinct positive integers m,n, the gcd of UV and
(mH−n)(mH+n) is < H^(1/36) for all sufficiently large exceptional p.
[SixthPredecessor](A211384SixthPredecessor.lean) bounds inherited
terms for nearby exceptional multipliers H < J ≤ 2H. If d divides
both p²−1 and q²−1, strip gcd(a(d),(a(p)−1)²(a(q)−1)²) from a(d).
The remaining quotient is less than (J−H)⁶ H^(27/100).
For sufficiently large exceptional p < q, set X = a(p) and Z = a(q).
[SixthRawGCD](A211384SixthRawGCD.lean) shows that if |H−J| = 2
then max(H,J)⁹ < (Z−X)¹⁰. [SixthRawLoss](A211384SixthRawLoss.lean)
excludes (H−J)(Z−X) = 4. More generally, [BridgeSeparate](bridge434/A211384BridgeSeparate.lean)
shows that with m = min(H,J) ≥ 2^10000, either |H−J|²⁰ > m¹⁹ or
(Z−X)²⁰ > m³⁹. It uses [SixthIndividual](A211384SixthIndividual.lean)
and [SixthPowerGap](A211384SixthPowerGap.lean).

[SixthTransfer](A211384SixthTransfer.lean) proves a **conditional** restriction.
Write U = YH+1, V = XH+1, UV = GP⁶R and H²−1 = GD as in the residual
case, with (RD)¹⁰⁰ < H. Assuming the eight-variable subspace theorem
[SubspaceEight](A211384SixthSchmidt.lean), for every fixed finite set
of primes and all sufficiently large H, some prime outside the set has
different exponents modulo 6 in (H+1)U and (H−1)V. At that prime R or D
has exponent indivisible by 6. This development proves the estimates,
algebraicity and nonvanishing needed for the reduction. The subspace
theorem itself remains an explicit hypothesis.

Two unconditional estimates apply in the same reduction. For
E = JC⁶, W = KF⁶ and E+2D = W+HI, use the eight integer coordinates
CʲF^(6−j) for 0 ≤ j ≤ 6, followed by I. Under the hypotheses
of `Critical`, [SixthDeterminant](A211384SixthDeterminant.lean)
puts all solutions for fixed J,K and Q⁵⁰⁰⁰ ≤ H ≤ Q⁵⁰⁰⁵, Q ≥ 2,
on one proper rational hyperplane. [SixthIntegral](A211384SixthIntegral.lean)
shows that for H ≥ 4 and the two twist exclusions, any nonzero integer
relation with coefficients of absolute value ≤ M requires
H ≤ 10⁸(JK)⁶M⁶. These statements allow the hyperplane to change
with Q.

For q = (p+1)/2 prime, let K = Y/a(q−1).
[BoxHalfBound](A211384BoxHalfBound.lean) shows that for H ≤ pᴰ,
with D fixed, either a(q)² < H²K³ or every prime power rⁿ dividing
a(q) is strictly smaller than a(q) and satisfies r²ⁿ < 56H⁴ a(q).
[ABCPairs](A211384ABCPairs.lean), checked in the combined development,
shows that in the latter case with a(q)² ≥ H²K³, for H bounded by
a fixed constant, A < M₁⁷. M₁ counts each prime occurring exactly once
in AB outside XY by including it once in a product.

For fixed nonnegative integers D, n and C, consider sufficiently large
prime pairs p+1 = 2q with 2 ≤ H ≤ pᴰ. Set E = a(q), K = Y/a(q−1)
and L = a(p+1)/E. If E^(n+1) ≥ H^(n+1) K^(n+2),
[ABCPellFive](A211384ABCPellFive.lean), `bounded_depth`, forces
A < M₁^145 or a stopping orbit of depth 3 ≤ m ≤ min(7,n+2)
with parameter P > (200H)^(100m). For H ≤ C the depth starts at 4.
[ABCPellChain](A211384ABCPellChain.lean), `chain_pairs`, allows
depths 3 through min(12,n+2) and gives exponent 123. These are
alternatives. The proofs use the [descent](A211384BoxChain.lean)
and run with the combined development.

For H ≤ C, [ABCPellConclusion](A211384ABCPellConclusion.lean)
now eliminates **all** of the short stopping orbits from the
multiplicity-one alternative. Thus for every fixed n and C, eventually
E^(n+1) < H^(n+1) K^(n+2) or A < M₁^145. The proof uses explicit
[cubic factors and Bézout identities](A211384ABCPellSmall.lean)
and a [depressed cubic estimate](A211384BoxDepressed.lean).
The height threshold in this argument depends on the coefficients.
For H ≤ pᴰ it leaves possible stopping depths 3 through 7 with H > C.

Without requiring q prime, [ABCPellGapScale](A211384ABCPellGapScale.lean)
uses G = a(q)−a(q−1) and the same K, L and E. For fixed n, D and T,
assume H, G and L−K are at most pᴰ. Eventually E^(n+1) < (HG²)^(n+1) K^(n+2)
or the descent stops at depth 3 through n+2 with parameter P > pᵀ.

[ABCPellGapConclusion](A211384ABCPellGapConclusion.lean) uses the
single quantity j = G max(L−K,0). For every fixed n,C, all sufficiently
large prime p = 2q−1 with H ≥ 2, H ≤ C and j ≤ C satisfy
E^(n+1) < (HG²)^(n+1) K^(n+2) or A < M₁^145, even for composite q.
If only Hj ≤ pᴰ holds, the same result allows an extra alternative
of a stopping orbit at depth 3 through min(7,n+2) with max(H,j) > C.
Without a bound on Hj, a further possibility is
0 < j and E ≤ (100Hj)^((100(n+2)+3)(n+2)).

[ABCPellGapModulus](A211384ABCPellGapModulus.lean) gives G+j ≤ W,
where W is the lcm of a(q/2) if q is even and a(2q/r) for every odd
prime r dividing q. In particular L ≤ K when q is a power of two.
For H ≥ 2 we have E < HKG gcd(E,Y), improved to E < HKG gcd(E,F)
when L ≤ K, with F = a(q−1).

[ABCPellCritical](A211384ABCPellCritical.lean) treats a different range.
If A ≥ M₅²⁰⁰⁰⁰ then some positive D with D¹⁰⁰ < H satisfies
H−1 ∣ 2DX and H+1 ∣ 2DY. For E = F+1 and K ≥ 4 this rules out
EHd² + K(H+1) = HK² for d = 1,2. These results use the displayed
height tests in `critical_first` and `critical_modulus`.

[ABCPellCriticalPair](A211384ABCPellCriticalPair.lean) eliminates both
first roots of the descent using [CriticalRoots](A211384ABCPellCriticalRoots.lean).
For sufficiently large prime pairs with A ≥ M₅²⁰⁰⁰⁰, if K < E then
L=K+d, 0 ≤ d ≤ 2 and ER+K(H+1)=HK² for a positive R. The product
(R−Hd²)(R−Hd²−d(H+1)) is a **nonzero** multiple of L.
Under the stronger condition A ≥ M₅^20000000,
[ABCPellTinyPair](A211384ABCPellTinyPair.lean) gives
X^1667 < K^7500 and H^4001 < K^6000. When K < E it also gives H < R^1600.
For arbitrary q=(p+1)/2 put G=E−F and W=a(p+1)/E. Under the same
stronger mass condition, [TinyGap](A211384ABCPellTinyGap.lean)
gives these two bounds on GK in place of K whenever
(G max(0,W−K))^12800 ≤ H. The proof uses a [polynomial identity](A211384ABCPellTinyReflect.lean)
and the rational root theorem. Without restricting W,
[Slope](A211384ABCPellSlope.lean) shows |uH−vGK|>m for every
pair of positive integers u,v ≤ m with m^1700 ≤ H.

For prime pairs p+1=2q with A ≥ M₅²⁰⁰⁰⁰, [BridgeHalf](bridge434/A211384BridgeHalf.lean)
shows E does not divide Y. If E divides sY for s positive then
E < (4s)^100000. Every squarefree divisor T of E coprime to Y satisfies
T⁴⁰ < X⁷. [BridgePrimeHalf](bridge434/A211384BridgePrimeHalf.lean)
proves X³³ < E¹⁰⁰ in the exceptional case, so for prime E one necessarily
has A < M₅²⁰⁰⁰⁰. The [paired result](bridge434/A211384BridgePaired.lean)
shows that if p² and q² both give unit steps then at least one of
the two satisfies its own strict mass inequality.
If E=r² with r prime and A ≥ M₅²⁰⁰⁰⁰, [BridgeSquareHalf](bridge434/A211384BridgeSquareHalf.lean)
forces r∣Y, r²∤Y and r∣H+1. In every twist D V = (H+1) K' F⁶
one has r∤K'F⁶. By [BridgeSquarePower](bridge434/A211384BridgeSquarePower.lean),
r occurs exactly once in H+1 and V and exactly twice in B.
It cannot divide a(p+1)/E. When K<E the two possibilities are K+1
and K+2. [BridgeSquareSize](bridge434/A211384BridgeSquareSize.lean)
gives H^139 < K^100 and H^19 < ((H+1)/r)^100.
[BridgeSquareGap](bridge434/A211384BridgeSquareGap.lean) gives |K−E| > rn
for n⁵ ≤ H². [BridgeSquareCommon](bridge434/A211384BridgeSquareCommon.lean)
gives E¹⁰⁰ < (8K gcd(H+1,a(q−1)))¹⁰⁰ H.

If E=r³ for r prime and A ≥ M₅²⁰⁰⁰⁰,
[BridgeUpperCube](bridge434/A211384BridgeUpperCube.lean) gives r∣Y,
E²⁰ < X⁹, or the exact identities V=(H+1)E², E+1=mH,
K=m(H+1) and a(p+1)=KE for some m>0.

Still assuming A ≥ M₅²⁰⁰⁰⁰,
[BridgeCover](bridge434/A211384BridgeCover.lean) gives one integer Z with
Z⁶³ < H such that x^(k−6) divides Z whenever xᵏ divides AB and k≥7.
In particular (xᵏ)⁹ < H in this range. For the same prime pairs,
[BridgePowerHalf](bridge434/A211384BridgePowerHalf.lean) proves that if
E=xᵏ then k≤6, even for composite x. For E=rᵏ with r prime and k≥3,
r is outside XY and occurs exactly six times in B. Thus the shared-prime
alternative for cubes is eliminated. In the exact cube case
[BridgePowerTwist](bridge434/A211384BridgePowerTwist.lean) gives P=rc
for the fresh-prime product, and DU=(H−1)Rc⁶ with RD nonsquare and R²D noncube.

For prime pairs with A ≥ M₅^20000000 put W=a(p+1)/E.
[RadPair](A211384ABCRadPair.lean) gives rad(a(p+1))^1000 < X^953.
Squarefree E forces X³³ < K⁸⁰. For W≠K, (rad(E)rad(W))²⁵ < X²⁴.

If A ≥ M₅^(10^13), [FineScale](A211384ABCFineScale.lean) uses the
[sharpened abc bounds](A211384ABCFine.lean) to bound both X/H³ and H³/X
by N=⌊H^(1/100000000)⌋. Here D V=(H+1)K'Z⁶ with D,K' ≤ N and
H²−1 dividing D(H(X+Y)+1). For each 1 ≤ s ≤ N,
[DivisorInterval](A211384ABCDivisorInterval.lean) excludes divisors of
sB below Y or above X at distance ≤ NH from Y. It excludes every divisor
of sA except X itself at distance ≤ NH from X. In particular a(p+1) > Y+NH,
so if p+1=2q with q prime, then 4a(q)>NH.
More generally, [rational_divisor_gap and rational_dual_gap](A211384ABCPellDivisor.lean)
exclude every nonzero offset of magnitude at most NH from bY or bX
for divisors of sB or sA respectively, where 1 ≤ b,s ≤ N.
Auxiliary tools for divisors near Y include
a [Hessian identity with a uniform gcd bound](A211384ABCHessian.lean),
[linear factors of binary cubics](A211384ABCCubicSplit.lean) and
[radical bounds for factors of sixth powers](A211384ABCSixthRad.lean).

Still assuming A ≥ M₅^(10^13), let p+1=2q, E=a(q), W=a(p+1)/E and
G=E−a(q−1). Suppose q is prime, or G and some J with a(p+1) ≤ Y+JE
both have 100000000th power at most H.
[Outer](A211384ABCOuter.lean) proves that a(p+1)/gcd(a(p+1),Y(H+1))
has 100000000th power greater than H.
[OuterProduct](A211384ABCOuterProduct.lean) then proves C^2000000000 > H,
where C is the product of distinct primes dividing a(p+1) but not XY
with exponent **exactly six in AB**. This locates some of the primes
from the predecessor B already at index p+1.
[DiagonalPair](A211384ABCDiagonalPair.lean) and
[DiagonalGap](A211384ABCDiagonalGap.lean) also prove
(rad(E) rad(W))^500000000 < X^499999999, including W=K.
Thus some prime repeats within E or within W. The two conclusions
alone do not establish that the repeated prime belongs to C.

[UpperCube](A211384ABCPellUpperCube.lean) proves that for any fixed
positive d,j the equation jr³+4dm²+j=2dm³+(j+d)m has no solutions
for all sufficiently large m.

[DiagonalRatio](A211384ABCDiagonalRatio.lean) takes J equal to one plus
the lcm of a(2q/t)/a(q/t) over odd prime divisors t of q.
Polynomial bounds in p on G and J suffice for the radical conclusion
for all sufficiently large p. The J bound is automatic for powers
of two and for q=2ᵏr with r an odd prime and (2ᵏ)³ ≤ (ln p)².

In the same range A ≥ M₅^(10^13), if q is prime and E=r³ for a prime r,
[NonexactHalf](bridge434/A211384BridgeNonexactHalf.lean) proves
E^2500 < X^1041 or V=(H+1)E².
For E²⁰ ≥ X⁹, [UpperScale](A211384ABCUpperScale.lean) gives E+1=mH
and positive j,d,I,c with j/d=(2m²−4m+1)/(H−1). For every fixed C
the reduced numerator or denominator of j/d exceeds C for sufficiently
large p. With N=max(100,j,d,I), N^1000000 ≤ m and N^25000000 ≤ H.
These integers satisfy

    jr³ + 4dm² + j = 2dm³ + (j+d)m
    Ic⁶ + d(2m+1) = d((r³+m)² + m²) + j.

Here dI cannot be a square and dI² cannot be a cube. By
[UpperSlope](A211384ABCPellUpperSlope.lean), none of T, TdI², T²dI²
is a cube either, where T=2dj².

[UpperSeparation](A211384ABCPellUpperSeparation.lean) proves a gap
between solutions for the same d,j,I. If 6j≠5d and m<n, then
(3m−2)^11 < (3n−2)^10. The height bound excludes 6j=5d eventually.

For E=r⁴ at a prime pair with A ≥ M₅^(10^13),
[FourthHalf](bridge434/A211384BridgeFourthHalf.lean) proves E^5000 < X^2777.
[FourthElim](A211384ABCFourthElim.lean) gives a separate direct argument
for small coefficients. For y=r², write DV=(H+1)ny³ and
m(y²−1)=(H+1)(ny−D) with ny>D. If H−1 divides DX, then
H < max(100,m,n,D)^7. Otherwise reduction modulo H forces n=D
and y=2H+1. Reduction modulo H−1 would give H−1 dividing 53D.

Even at A ≥ M₅²⁰⁰⁰⁰, [FreshBound](bridge434/A211384BridgeFreshBound.lean)
gives E^500 < X^293 at prime pairs with gcd(E,Y)=1.
This does not require E to be a perfect power.

For the same prime pairs with A ≥ M₅^(10^13), let c=gcd(E,Y)
and g=gcd(E/c,H+1). [GcdHalf](bridge434/A211384BridgeGcdHalf.lean)
shows g divides c and c^4000 ≤ H implies E^500 < X^293 (cg)^250.
This uses the [quadratic residue](bridge434/A211384BridgeGcdQuadratic.lean)
and [cubic approximation](bridge434/A211384BridgeGcdAvoid.lean).

For any z, let C(z) be the product of primes outside XY of exponent
exactly six in AB whose **squares** divide z. Let D(z) use primes
dividing gcd(Y,H+1) of exponent exactly two in AB whose squares divide z.
[RepeatedOld](A211384ABCRepeatedOld.lean) proves the following under
the same hypotheses.

* For K=W, H < C(E)^1000000000. If K^100 ≤ X^27, X < C(E)^1000.
* For K≠W, X < (C(E)C(W))^400 or X < (D(E)D(W))^61.
  The latter product divides both gcd(Y,H+1) and EW−Y. Its primes
  occur twice in just one of E,W and never in B/(EW).

Return to sufficiently large primes p with a(p²)=a(p²−1)+1 and A ≥ M₅^(10^13).
Suppose p+1=2q with q prime, E=a(q)=r³ with r prime, and E²⁰ ≥ X⁹.
Put m=(E+1)/H.
[UpperFactors](A211384ABCUpperFactors.lean) gives m=gh with g=gcd(m,r+1),
g^1000 ≤ m^401 and m^599 ≤ h^1000. Here h divides r²−r+1,
every prime divisor of h is 1 modulo 6 and (r+1)/g divides H.
The [count](A211384ABCPellUpperCount.lean) bounds the number of
such sufficiently large p with T ≤ m ≤ 2T by (2T)^(3/1000000)
for T ≥ 10^10. For integers T ≥ 1 the count with m ≤ T is at most
(1+⌊log₂ T⌋)(2T)^(3/1000000).

For the same upper cubes, the weaker hypothesis A ≥ M₅²⁰⁰⁰⁰ suffices
for [CubeCopy](A211384ABCCubeCopy.lean). The exponent of r is three
in a(p+1) and six in B. Put Z=a(2(p−1))/Y. For k=4,5,6 either rᵏ divides Z
or the [first divisor](A211384ABCLocate.lean) t of 2(p−1) with rᵏ dividing
a(tq) satisfies t ≥ 3. In the second case, the lcm L of the terms at proper
divisors of tq has r-adic valuation j with 3 ≤ j < k. The rounding factor
supplies the missing copies and (r^(k−j)−1)L ≤ a(tq−1).

If A−a(p(p−1)) ≤ X, [CubeShort](A211384ABCCubeShort.lean) proves
Z < r², so all three powers enter by rounding.
[CubeRange](A211384ABCCubeRange.lean) shows that r⁵ dividing a(tq)
with t positive implies p < (8t)^400. Indeed, a(t(p+1)) inherits
three copies from a(p+1) and its quotient must be at least r². The
prime estimates at the growing scale exclude this for small t.
This still permits a late occurrence at p²−1 itself.

[SixthRelative](A211384SixthRelative.lean) compares two exceptional
steps with bases X,Z and multipliers H < J ≤ 2H. For sufficiently
large H and |X−Z|¹⁰ ≤ H¹⁹, the gcd of either sixth root from one step
with either root at the other has fortieth power less than H.

[TightProduct](A211384TightProduct.lean) proves a(kv)≥min(a(k),k+P)·a(u)
for k≥1, 2≤u≤v and P the number of primes in (u,v].
[Amplification](A211384TightAmplification.lean) gives the additional
bound min(2a(k),P+2)·a(u) when k≥4, (k−1)(v−u)≤u and a(i+1)≤2a(i)
for every 4≤i<k.
For j≥2 such that a(j²)/a(j) is prime and coprime to a(j), the
[scaling argument](A211384TightStable.lean) gives
a(j²v)≥min(j·a(j²),P+2)·a(u) if (j²−1)(v−u)≤u. The [examples](A211384TightNineteen.lean)
j=3,5,19 have j·a(j²)=60,1085,1206577273 respectively.

Two explicit consequences hold at every index beyond the stated cutoffs.
[Power](A211384TightPower.lean) gives n^17<a(n)^5 for n≥945.
[Sextic](A211384TightSextic.lean) gives n^6<a(n) for n≥23940.
Both proofs use a [prime count](A211384TightSupply.lean). The second
uses a [verified prefix](A211384TightTable.lean) for the [initial bounds](A211384TightSexticSeeds.lean).

The [coloring argument](A211384BoxColor.lean) selects primes whose terms
are coprime to each other's predecessors. The [cost of separated pairs](A211384BoxColorCross.lean)
gives a [recurrence](A211384BoxColorCount.lean) for sufficiently large
k and d=⌊k/20000⌋. Either a(2ᵏ)>dᵈ or a(4ᵏ)>2ᵈa(2ᵏ⁻¹)².
[BoxColorGrowth](A211384BoxColorGrowth.lean) deduces bᵇ ≤ a(n)^262144
for b=⌊log₂ n⌋ and all sufficiently large n. This gives a quantitative
superpolynomial lower bound without a unit-step assumption.
[BoxPolynomial](A211384BoxPolynomial.lean) then gives arbitrarily large n,t
with n ≤ t^(32(⌊log₂⌊log₂ n⌋⌋+1)) such that a(u²) > u^(1/1048576) a(u)²
for every integer u in [n,nt].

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
  MillionBatch{16..19} MillionChecked
build_a211384 FreeResidue ResidueJoint ResidueCRT ResidueLift ResidueRigid \
  ResidueFourth ResidueFifth ResiduePair ResidueQuartic ResidueDisparity \
  ResiduePell FreeJump FreeSparse FreeSemi Reverse FourBoxes Extended ResidueBound
build_a211384 ExactCover FourCheck ChebFloor ChebWeight ChebPrime ExactThree \
  FreeLargest FreeGeneral FreeCommon ExactHalf LowPredecessor LowHalf SixthGap \
  SixthSplit SixthSquare ExactScale ExactVieta LowGap LowMass SixthCount \
  SixthScaled ExactLattice ExactOrbit LowBound LowMaximal SixthCube \
  ExactShort ExactNested LowSharp LowExact SixthTwist ExactDouble \
  ExactMiddle LowTrichotomy SixthInterval ExactCRT ExactDrop ExactSecond \
  LowSieve ExactChain ExactAfter ExactParity LowTail ExactQuarter \
  LowPrefix ExactFall LowIntersection ExactPrevious LowFresh ExactFactor \
  LowPrime LowMany LowEvent SixthError SixthAuxiliary SixthDepressed \
  SixthNorm SixthShort SixthResultant SixthField SixthTaylor \
  SixthAvoid SixthProduct SixthMatrix SixthVector \
  SixthSchmidt SixthGrowth SixthCore SixthNormalize SixthTransfer \
  SixthRows SixthDeterminant SixthLiouville SixthHeight SixthIntegral
printf '%s\n' 'import A211384SquareBound' 'import A211384MillionChecked' \
  '#print axioms A211384SquareBound.squarefree' \
  '#print axioms A211384Million.bounded' | lake env lean --stdin
```

The optional [extended checker](A211384Extended.lean) takes a proposed
table, verifies each hint and term against the recurrence and rejects
any extra composite unit step. The following small reproducibility test
uses the same prefix through 500000. Larger generated bounds are only
proved after every batch and the final module have passed.

```sh
python3 "$src/extend211384.py" "$out" 625000
for suffix in ExtData00 ExtLookup ExtBatch{000..004} ExtChecked
do
  name="A211384$suffix"
  lake env lean -j1 --root="$out" -o "$out/$name.olean" "$out/$name.lean" || break
done
```

To reproduce the full check, use 2250000 in place of 625000
and the suffixes `ExtData{00..13} ExtLookup ExtBatch{000..069} ExtChecked`.
Once the full table is built, run `build_a211384 CompositeExtended CompositePeriods`.

[ResidueBound](A211384ResidueBound.lean) proves a separate test at
prime squares. Given d dividing p²−1, let m = a(d)/gcd(a(d), X−1).
The unit step forces m to divide XH+1. If gcd(X,m)>1 this is impossible.
Otherwise any r in [1,m] with m dividing Xr+1 is a lower bound on H.
[residue211384.py](residue211384.py) supplies d,r pairs to the kernel.
After checking the extended table through 2250000, run
`python3 "$src/residue211384.py" "$out" 2250000` and repeat the Lean
loop with suffixes `ResBatch{000..044} ResChecked`. The final module
proves the growth bounds and excludes equality A=X². The latter uses
the unit step forced by equality and the direct check of the small cases.

With `ResChecked` in the output directory, run
`python3 "$src/crossings211384.py" "$out" 7500000` and repeat the Lean
loop with suffixes `FourBatch{000..104} FourChecked`. This checks 342180
additional prime indices by the four-crossing comparison. Lean checks
the arithmetic witnesses and composite exclusions independently of
the generator's sieve, then combines all 105 batches with the earlier bound.

For the standalone abc development, use the `lean` project in
[openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
with Lean 4.34.1 and its pinned Mathlib. Use a fresh shell and repeat
the path and function setup above. Build the proof module before its
applications. The sequence here is a standalone copy of the recurrence.

```sh
lake build OAI.NumberTheory.ABC.Effective.Main
build_a211384 ABCSequence ABCRadical ABCSquare ABCPredecessor ABCCross \
  ABCFresh ABCOutside ABCSix ABCMass ABCTwo ABCRange ABCWindow ABCSlack \
  ABCResidual ABCDifference ABCDepressed ABCThin ABCCubic ABCHeight \
  BoxCubic ABCNonsplit ABCRoots ABCEarly ABCBilateral SixthCompare SixthRatio \
  SixthLogarithm SixthRays SixthShift SixthPeak SixthCombined SixthShiftLoss \
  SixthShiftGCD SixthShiftResidue SixthNearby SixthPredecessor \
  SixthCarrier SixthRawGCD SixthRawLoss
printf '%s\n' 'import A211384ABCSix' \
  '#print axioms A211384ABC.eventually_six' \
  '#print axioms A211384ABC.eventually_not_power' | lake env lean --stdin
```

For counting, use a separate Mathlib 4.36.0 Lake environment, a fresh shell
and the same function and path setup. Build the two standalone developments
separately, as each root defines its own copy of the sequence.

```sh
build_a211384 Sieve LogCount Strong Single Uniform AllPowers Many \
  SquareSieve Before Collisions Conflict
build_a211384 Super BoxWindows Windows
build_a211384 SuperTripleCost SuperTripleWeight SuperTripleProduct SuperTripleIntervals SuperTripleOdd SuperTripleEven SuperTripleFive SuperTripleGrowth SuperTripleMain
build_a211384 SuperTripleRows SuperTriplePrescribed SuperTripleMany SuperTriplePrimeBlocks SuperTripleSeveral
build_a211384 SuperTripleFirst SuperTripleSpike SuperTripleBand SuperTripleLocal SuperTripleBands SuperTripleSixth
build_a211384 SuperTripleChartCheck SuperTripleChartData SuperTripleChartRows SuperTripleChartMain SuperTripleTiny SuperTripleSmooth SuperTriplePlan SuperTripleScale SuperTripleCard SuperTripleBelow SuperTripleMiddle SuperTripleUpper SuperTripleFinite SuperTripleMesh SuperTripleWide SuperTripleSeven
build_a211384 SuperTripleTotal SuperTripleShift SuperTripleProportion SuperTripleUniform SuperTripleBinary SuperTripleChainBound SuperTripleSampling SuperTripleEvenUniform SuperTripleAllUniform
build_a211384 SuperTripleLink SuperTripleGap SuperTripleCells SuperTripleContinuous SuperTriplePowers SuperTripleChain SuperTripleNarrow SuperTripleTwoSides SuperTripleRatio
build_a211384 SuperTripleGridPrice SuperTripleGridDifference SuperTripleGridLift SuperTripleGridChoice SuperTripleGridMain SuperTripleGridTelescope SuperTripleGridProfile SuperTripleGridFour SuperTripleGridRestrict SuperTripleGridSlopes SuperTripleGridRatios SuperTripleGridAdapt SuperTripleGridPower SuperTripleGridReflect SuperTripleGridNear SuperTripleGridInterval
build_a211384 SuperTripleProgression SuperTripleRough SuperTripleReduced SuperTripleRelative SuperTripleDenominator SuperTriplePowerRows
build_a211384 SuperTripleGridFourth SuperTripleGridStrict SuperTripleGridRigid SuperTripleGridFive SuperTripleGridTail SuperTripleGridModel SuperTripleGridExact SuperTripleGridFinite SuperTripleGridIncompatible SuperTripleGridFifth SuperTripleGridUnconditional SuperTripleGridDense SuperTripleGridPartner SuperTripleGridSquared SuperTripleGridPrime
build_a211384 SuperTripleBoundary SuperTripleResetFactors SuperTripleSixBoundary
build_a211384 SuperTriplePairWindow SuperTriplePairScales SuperTriplePairUniform SuperTriplePairGcd SuperTriplePairFixed SuperTriplePairBase SuperTriplePairRows SuperTriplePairDeletions SuperTriplePairSupport SuperTriplePairSemi SuperTriplePairRemainder SuperTriplePairAll
build_a211384 SuperTriplePairSize SuperTriplePairAvoid SuperTriplePairPowers SuperTripleGrid SuperTripleSixGrid SuperTripleSixLower SuperTripleThirdGcd SuperTripleThirdRect SuperTripleThirdPrimes SuperTripleThirdDrop
build_a211384 SuperTriplePlateauSize SuperTriplePlateauBridge SuperTriplePlateauCube SuperTriplePlateauRegion SuperTriplePlateauRows
build_a211384 SuperTriplePlateauLayer SuperTriplePlateauGrid SuperTriplePlateauLarge SuperTripleWalk SuperTripleWalkFactors SuperTripleWalkCyclotomic SuperTripleWalkTransfer SuperTripleWalkTotient SuperTripleWalkGrowth
build_a211384 SuperTriplePlateauMoreSieve SuperTriplePlateauMoreFraction SuperTriplePlateauMoreHarmonic SuperTriplePlateauMoreShift SuperTriplePlateauMoreBasic SuperTriplePlateauMoreMeet SuperTriplePlateauMorePower SuperTriplePlateauMoreGrowth
build_a211384 SuperTriplePlateauMoreRows SuperTriplePlateauMoreAny SuperTriplePlateauMoreProduct SuperTriplePlateauMoreReserve
build_a211384 SuperTripleInteriorFalls SuperTripleInteriorBlocks SuperTripleInteriorShared SuperTripleInteriorMass SuperTripleInteriorPrimes SuperTripleInteriorFamily SuperTripleInteriorStep SuperTripleInteriorCounting SuperTripleInteriorAverage SuperTripleInteriorTotal SuperTripleInteriorDense SuperTripleInteriorAlmost
build_a211384 SuperTriplePlateauLift
build_a211384 SuperTripleInteriorPrimePower SuperTripleInteriorSum SuperTripleInteriorAvoid SuperTripleInteriorOutside SuperTripleInteriorMulti
build_a211384 SuperTriplePlateauSpread SuperTriplePlateauInside SuperTriplePlateauConstant SuperTriplePlateauDilation SuperTriplePlateauExponent SuperTriplePlateauBlock
build_a211384 SuperTriplePlateauWindow SuperTriplePlateauAmplify SuperTriplePlateauGeometric SuperTriplePlateauDense SuperTriplePlateauClose SuperTriplePlateauNarrow SuperTriplePlateauRise SuperTriplePlateauSupport SuperTriplePlateauExceptional
build_a211384 SuperTripleInteriorAligned SuperTripleInteriorProgression
build_a211384 SuperTripleDualBands SuperTripleDualDirect SuperTripleDualFixed
build_a211384 SuperTripleDualCluster SuperTripleDualRecord SuperTripleDualTangent
build_a211384 SuperTripleDualGap
build_a211384 SuperTripleDualHalf SuperTripleDualComparable SuperTripleDualSemi
build_a211384 SuperTripleDualSquare
build_a211384 SuperTripleDualWide SuperTripleDualRun SuperTripleDualSaturate SuperTripleDualSharp
build_a211384 SuperTripleDualZone SuperTripleDualDense SuperTripleDualDilations
build_a211384 SuperTripleDualDistinct
build_a211384 SuperTripleOffsetPower SuperTripleOffsetEndpoint SuperTripleOffsetBalance
build_a211384 SuperTripleOffsetAll SuperTripleOffsetPrevious
build_a211384 SuperTripleOffsetMass SuperTripleOffsetSelect SuperTripleOffsetNarrow
build_a211384 SuperTripleOffsetGain SuperTripleOffsetPowerGain SuperTripleOffsetOrdered
build_a211384 SuperTripleOffsetFull SuperTripleOffsetVariable SuperTripleOffsetExact
build_a211384 SuperTripleOffsetThreshold
build_a211384 SuperTripleOffsetDivisors SuperTripleOffsetAnyDrop SuperTripleOffsetWitness
build_a211384 SuperTripleOffsetTwo SuperTripleOffsetMutual SuperTripleOffsetShift
build_a211384 SuperTripleOffsetDouble
build_a211384 Box BoxUpper BoxProducts BoxBlock BoxScale VonMangoldt \
  BoxExcluded BoxSequence Vaughan BoxInterval Bilinear BoxUniform Weights \
  BoxTypeI BoxMoments BoxTypeII TypeI BoxCut BoxTriangle Gram BoxCauchy \
  BoxUniformHit BoxSplit BoxCorr BoxLimit BoxFejer BoxPrimeError BoxStrict \
  BoxEffective BoxEffectiveBand BoxEffectiveIntervals BoxExplicit \
  BoxVariable BoxConstants BoxGrowth BoxBudget BoxScaled BoxConclusion \
  BoxPacking ShiftBox BoxCount ShiftCover BoxDensity ShiftGrowth BoxScales \
  ShiftPrefix ShiftPrime ShiftAbel ShiftTransfer ShiftFejer ShiftVariable \
  ShiftInterval BoxTransverse BoxLargest \
  BoxColor BoxColorCross BoxColorCount BoxColorGrowth BoxPolynomial \
  ShiftQuotient ShiftMargin BoxHalf BoxHalfStep \
  BoxFactors BoxHalfBound BoxCubic BoxChain
build_a211384 TightProduct TightAmplification TightStable TightNineteen \
  TightDifference TightExponential TightAtReal TightKernel TightCheb \
  TightSupply TightSeeds TightPower TightTable TightSexticSeeds TightSextic TightPacking TightExact TightResidual TightTail \
  TightMoments TightBilinear TightWave TightBand TightCover TightCutoff
```

For the standalone prime-pair results use Lean and Mathlib 4.33.1 and a
fresh output directory with the same shell setup.

```sh
build_a211384 ABCSequence SplitEarlier SplitHalf SplitOdd SplitCarry SplitPower SplitParity SplitOrder SplitPair SplitScale SplitFinal SplitGcd SplitBound SplitCases
build_a211384 GreedyMirror GreedyStep GreedyScaled GreedyTransfer GreedyLarge GreedySmall GreedyHalf
build_a211384 GreedyRoots GreedyRootBound GreedyMissing GreedyNormalize GreedyCriterion \
  GreedyCancel GreedyReduce GreedyAbsolute
build_a211384 GreedyEgyptian GreedyDenominators GreedyRatio GreedyQuotient GreedyDefect \
  GreedyDirect GreedyLattice GreedyAligned GreedyLocation GreedyAlternative
build_a211384 GreedyEven GreedyBlock GreedyWindow GreedyPrefix GreedyGrowth
build_a211384 GreedySpacing GreedyBarrier GreedyLocate GreedyDivide GreedyRemainder \
  GreedyShared GreedyFork GreedyForward GreedyCrossing GreedyRight GreedyProduct \
  GreedyProducts GreedySide GreedyDouble GreedyOffset GreedyLower GreedyThird GreedyTest
build_a211384 GreedyQuadratic GreedyOrbit GreedyParity GreedyBranch GreedyGain \
  GreedyThree GreedyTriple GreedyCollapse GreedyBand GreedyGapSquare GreedyClassify \
  GreedySplit GreedyBalanced GreedyPowerPair GreedyNoGain GreedyForce GreedySystem GreedyRoute
build_a211384 GreedyRectangle GreedyDiagonal GreedyEndpoints GreedyCliff \
  GreedyPoint GreedyRightTail GreedyTail
build_a211384 GreedySides GreedyReflect GreedyUpper GreedyReflectedPair GreedyLcm GreedyOffsets
build_a211384 GreedyReverse GreedyRewind GreedyRanges GreedyCover GreedyBackOrder \
  GreedySingleSplit GreedyTwoBounds
build_a211384 GreedyResiduals GreedyStability GreedyCoprimeGaps GreedyCountGap \
  GreedyDirection GreedySlope GreedyFlat GreedyJumpAlternative GreedyClose
build_a211384 GreedyMesh GreedyShift GreedyRepeat GreedySecondDescent GreedyOnce \
  GreedyOverlap GreedyTwoSquares GreedyPreceding GreedyDichotomy
build_a211384 GreedyPenultimate GreedyDoubleFactor GreedyDoubling GreedyDoubleGap \
  GreedyDoubleGeneral GreedyNested GreedySpaced GreedyFactorChain GreedyChainDescent \
  GreedySquared GreedySquareWidth GreedyQuartic GreedyResidueShape GreedyQuarticSharp
build_a211384 GreedyMeans GreedyPowerMean GreedyHigher GreedyCrossPair GreedyCrossRight GreedyFlank
build_a211384 GreedyCrossLift GreedyLocalInverse GreedyLocalDescent
build_a211384 GreedyMixedStep GreedyMixedChain GreedyMixedPerm GreedyMixedDescent \
  GreedyMixedSquare GreedyMixedPrimes GreedyMixedSplit GreedyMixedJump GreedyMixedTriple
build_a211384 GreedyStride GreedyRisePair GreedyRiseRoot GreedyRiseSquare GreedyRiseTail \
  GreedyRiseSmall GreedyRiseFilter GreedyRiseRigidity GreedyRiseException \
  GreedyRiseBound GreedyRiseNeighbor GreedyRiseWidth GreedyRisePrevious
build_a211384 JumpSource JumpNeighbors JumpDivisor JumpBudget JumpEndpoint JumpPrecursor JumpLeft JumpShort
build_a211384 ProngQuotient ProngTail ProngDrop ProngHalf ProngShort ProngConstant ProngBracket ProngGap ProngException ProngQuartic ProngInterior ProngPreceding ProngCrowd ProngNear ProngMirror ProngThreeSteps ProngPair ProngMidpoint ProngSplit
build_a211384 ProngClimb ProngEntry ProngFall ProngStart ProngTwice
build_a211384 ProngThree ProngSix ProngSixGap ProngFinal
build_a211384 ProngSharp
build_a211384 DropCarry DropScale DropSource DropSplit
build_a211384 GreedyRiseThreshold GreedyRiseBand GreedyRiseMargin GreedyRiseDouble
build_a211384 GreedyRiseEdge
build_a211384 EdgeHalf EdgePower EdgeCarry EdgePowerStep
build_a211384 GreedyDoubledStep GreedyRatioWindow GreedyRatioDescent
build_a211384 ProngCross ProngParity ProngQuarter ProngQuarterStep ProngAlign ProngSimul ProngAlignPower ProngBoxes ProngTwoBoxes ProngExcluded ProngSeparation
build_a211384 ProngNested ProngPlateau ProngThreeBoxes ProngCenter ProngInject ProngLarge ProngPack ProngOrdered ProngOrderedPack ProngReverse ProngSlopes ProngCount ProngTotal ProngCubic ProngRect ProngFixed
build_a211384 ProngInitial ProngFirstBox ProngFirstStep ProngPairArith ProngPairGrid ProngPairClass ProngPairCases ProngPairRise ProngPairQuad ProngPairZero ProngPairRoots ProngPairConclusion
build_a211384 ProngPairNorm ProngPairNormBound ProngPairNormConclusion
build_a211384 ProngPairFamily
build_a211384 GreedyStreamMod GreedyStreamRun GreedyStreamCheck
```

The optional eight-million computation needs only the preceding modules.

```sh
printf '%s\n' 'import A211384GreedyStreamCheck' '#eval A211384StreamTest.check' | lake env lean -j1 --stdin
```

For the five-million proof, continue from the 4.33.1 greedy modules.
Use a **fresh** directory for these generated modules because some names
also occur in the unrelated proof from `crossings211384.py`. The Python
scripts [four211384.py](four211384.py) and [five211384.py](five211384.py)
write about 611 MB of Lean source. [GreedyTable](A211384GreedyTable.lean)
checks the lookup table and the intervals between checkpoints 500 steps
apart. [GreedyFifth](A211384GreedyFifth.lean) recovers 6∣a(47⁴) as well.
[GreedyBoundary](A211384GreedyBoundary.lean) uses monotonicity to check
growth in blocks, with [GreedyScan](A211384GreedyScan.lean) supplying the
checks. [GreedyBases](A211384GreedyBases.lean) propagates common factors
to every higher power. The generated data and Python are outside the
trusted proof. [GreedyReader](A211384GreedyReader.lean) uses the checkpoints
to check [divisibility witnesses](A211384GreedyRows.lean). Each witness
finds an earlier term a(pʲ) sharing a divisor with a(d) for d∣pᵉ−1.
[GreedyAllowed](A211384GreedyAllowed.lean) excludes the corresponding
multiples of e once the finite check implies k≥j. The following commands use zsh or Bash.

```sh
build_a211384 GreedyTable GreedyFifth GreedyBoundary GreedyBases
cert=$(mktemp -d)
export LEAN_PATH="$cert:$LEAN_PATH"
python3 "$src/four211384.py" "$cert"
python3 "$src/five211384.py" "$cert"
check_greedy_data() {
  for suffix in "$@"
  do
    name="A211384$suffix"
    lake env lean -j1 --root="$cert" -o "$cert/$name.olean" "$cert/$name.lean" || return 1
  done
}
check_greedy_data FourData{00..19} FourLookup FourBatch{000..159} FourComplete
check_greedy_data FiveLookup FiveBatch{00..59} FiveComplete
for suffix in GreedyScan GreedyFive GreedyReader GreedyRows GreedyAllowed GreedyBaseLists \
  GreedyConclusion GreedyWindowCheck GreedyClues GreedyCompositeScan GreedyCompositePower \
  GreedySmooth GreedySmoothTables GreedySmoothBounds GreedyOddMember GreedySmoothTower \
  GreedyTowerResidues GreedyOddTables GreedyOddShapes GreedyStreamLink GreedyTightLarge
do
  build_a211384 "$suffix" || break
done
build_a211384 AdjacentWidth AdjacentAlign AdjacentPack AdjacentGap AdjacentAny \
  AdjacentReverse AdjacentSquare ScaleTransfer ScaleReverse AdjacentBoth \
  AdjacentPlateau AdjacentAvoid AdjacentTable
build_a211384 AdjacentRound AdjacentLarge AdjacentProduct
build_a211384 GlobalTriple GlobalLink GlobalFull GlobalPlateau
build_a211384 GlobalTransfer GlobalModulus
build_a211384 GlobalTwenty GlobalAmplify
build_a211384 GlobalFifty ScaleStride
build_a211384 GlobalReverse ScalePeriod
build_a211384 ScaleAmplification ScaleFirst ScalePowerProduct ScalePowerOffset
build_a211384 ScaleOffsetJump ScaleSeparated
build_a211384 ScaleCancel ScaleUnaligned ScaleLow ScalePair ScaleThree ScaleDensity ScaleDefect ScaleBalance
build_a211384 ScaleEarlier ScalePowerFloor ScaleSinglePrime ScalePartial
build_a211384 GlobalPrimes GlobalShort GlobalSix
build_a211384 GlobalBounds GlobalTight GlobalDeficit
build_a211384 GlobalCorners GlobalObstruction GlobalSmallProduct GlobalSplit
build_a211384 GlobalUnbalanced
build_a211384 ScaleLucas ScaleWitnesses ScaleScan ScaleAny ScaleEvery
build_a211384 ScaleJoint ScaleJointDefect ScaleRapid
build_a211384 ScaleLongWitnesses ScaleLongScan ScaleLongEvery ScaleFree
build_a211384 ScaleSpan ScaleRecord ScaleSurge ScaleThreshold ScaleDilations ScaleMinima ScaleFork ScaleDilationDescent
build_a211384 ScaleNoDrop ScaleTwoFactors ScaleHalf
build_a211384 ScalePrimeDrop ScaleStrongDrop ScalePrimeReduction
build_a211384 GlobalTables GlobalOddSupport GlobalTotient GlobalFinite GlobalNeighbour GlobalPair GlobalDivisors GlobalSharper
build_a211384 GlobalOdd113 GlobalEven113 GlobalFiltered GlobalOddReduce GlobalEvenBound GlobalSmallCycle GlobalOnly109 GlobalMixed113 GlobalFinite113 GlobalNeighbour113 GlobalPairCore GlobalPair113
build_a211384 GlobalSieve GlobalOrbit GlobalOrbitUse GlobalOdd131 GlobalShape137 GlobalData91 GlobalRows7x127 GlobalRows17x127 GlobalRows67x127 GlobalRows97x127 GlobalRows103x127 GlobalRows721x127 GlobalRows1751x127 GlobalTab35 GlobalRows17x73 GlobalRows41x73 GlobalRows113x109 GlobalTab1547 GlobalRows101x59 GlobalFamilies137 GlobalSieveFast GlobalSeal91 GlobalFinite137 GlobalNeighbour137 GlobalPure137 GlobalDown137 GlobalMixed137 GlobalPair137
build_a211384 EdgeGrid EdgeMarks EdgeFinite
build_a211384 EdgePrime EdgeExchange EdgePairCheck EdgePairLarge EdgeDescent
build_a211384 EdgeGlobal EdgeLinear
build_a211384 EdgeFollow EdgeCongruence EdgeSemi EdgeTriple
build_a211384 EdgeBertrand EdgeThreePrimes EdgeTripleBound EdgeSeven
build_a211384 EdgeShortPrime EdgeStable EdgeAvoid EdgeRatio
build_a211384 EdgeAP EdgeTriplesLow EdgeTriplesHigh EdgeNine
build_a211384 EdgeTail EdgeTailPrime EdgeTailCount
build_a211384 EdgeTailChain EdgeReset
build_a211384 EdgeNineGap EdgeFiveJump EdgeSpan EdgeEightyThree EdgeRowsA EdgeRowsB EdgeRowsC EdgeEighty
build_a211384 EdgeJumpSum EdgeMixedCost EdgeJumpRange EdgeJumpProduct EdgeCostExamples EdgeInitial EdgeHalfGrowth
build_a211384 EdgeFourth EdgeSemiReset EdgeSemiGcd EdgeSemiTable EdgeSemiClosed
build_a211384 EdgeUniversalReset EdgeUnaligned
build_a211384 GreedyDisjoint GreedyReduced GreedyBlockResidue
build_a211384 EdgeReduced EdgeHalfResidue EdgeResiduePrime EdgeResidueDescent EdgeResidueFull
build_a211384 EdgeSevenFour
build_a211384 TriEight TriFour
build_a211384 TriSeed TriDrop
build_a211384 TriBudget TriPowers
build_a211384 TriNine TriCross
build_a211384 UniversalGraph UniversalEven UniversalOdd UniversalPair
build_a211384 UniversalTree UniversalCert UniversalJump
build_a211384 DilationExchange DilationSeparated DilationSharp
build_a211384 TriOnly
build_a211384 TriReset TriPrevious UniversalPrevious
build_a211384 DilationSurplus DilationTwin DilationHalf DilationSingle
build_a211384 TriFiveGrid TriFiveHalf
build_a211384 DilationReduced DilationBudget DilationOrdered DilationDescent DilationSweep DilationSweepCorner DilationCheckSweep
build_a211384 UniversalOrbit UniversalData59 UniversalData73 UniversalData109 UniversalMixed UniversalShape UniversalEvenShape UniversalPure UniversalNeighbour UniversalRows127A UniversalRows127B UniversalRows127C UniversalRows73 UniversalRows59A UniversalRows59B UniversalRows167A UniversalRows167B UniversalRows167C UniversalRows167D UniversalRows167E UniversalPair190 UniversalEvenOdd UniversalOddEven UniversalPair262
build_a211384 TriFiveGap
build_a211384 TriCofactors
build_a211384 TriSixth TriSixthPrime TriSixthFour
build_a211384 DilationRectangle DilationConsecutive DilationPrimeBand DilationPrimeTail DilationTwinPower DilationPrimeReset DilationPrimeCover DilationPowerGcd DilationPowerExclude DilationPowerOffset DilationNearPower DilationNearCorner
build_a211384 TriSelect TriDiscard TriCut TriCost
build_a211384 UniversalBudget UniversalProth UniversalRange UniversalDynamic UniversalRange0 UniversalRange15 UniversalRange30 UniversalRange45 UniversalRange60 UniversalRange75 UniversalRange90 UniversalRange105 UniversalRange120 UniversalRange135 UniversalRange150 UniversalCovered UniversalGrowth UniversalQuartic UniversalProngs UniversalTwo UniversalLadder UniversalRaised UniversalClimb UniversalTen UniversalProduct UniversalDescent UniversalEdge UniversalRows UniversalJoint
build_a211384 DilationSixthCheb DilationSixthUpper DilationSixthPrimes DilationSixthMiddle DilationSixthStable DilationSixthGlobal TriNineFull
build_a211384 DilationMany47 DilationSteady47 DilationGrid47 DilationGridBounds DilationGridFifteen DilationGridHigh DilationGridScale DilationGridPower DilationGridCut DilationGridDescent DilationGridStrong
build_a211384 TriPrimeCost TriPrimeBelow TriFiveBelow TriTopReset TriTopCross UniversalFiber UniversalLoss
build_a211384 ShortTerms ShortData ShortWeigh ShortMain ShortBatch0 ShortBatch1000 ShortBatch2000 ShortBatch3000 ShortBound ShortEdge ShortSupply ShortMass ShortSample UniversalFive
build_a211384 TenthTerms TenthWeigh TenthData TenthBatch0 TenthBatch1000 TenthBatch2000 TenthBatch3000 TenthBound TenthMain TenthEdge TenthSupply TenthMass TenthSample
build_a211384 ShortGrowth ShortNinth ShortTen
build_a211384 TenthRestriction TenthCompare TenthCross TenthLow TenthJump
build_a211384 ShortCrossNine ShortCrossTwin ShortCrossSplit ShortCrossExact ShortCrossHigh ShortInterior ShortHighFour ShortHighThree ShortHighDouble ShortLowFour ShortResidue ShortResidueNine ShortAnchor ShortAmplify ShortBlocks ShortModulus ShortAPFactorial ShortAPProduct ShortAPLog ShortAPUpper ShortAPMargin ShortAPCount ShortAPSample ShortDescent
build_a211384 APCharacter APLists APUpper APLower APBudget APCount APMany APThreeChar APThreeData APThreeBatch0 APThreeBatch500 APThreeBatch1000 APThreeBatch1500 APThreeCheck APThreeSample APFourData APFourGrid APFourSample APFourGrowth
build_a211384 UniversalNumerator UniversalLattice UniversalProper UniversalLatticeGap UniversalLatticeSquare UniversalLatticePower UniversalLatticeCount
build_a211384 APThreeGrowth APSplitUpper APSplitBudget APNinthData APNinthBatch0 APNinthBatch700 APNinthBatch1400 APNinthBatch2100 APNinthBatch2800 APNinthBatch3500 APNinthBatch4200 APNinthBatch4900 APNinthCheck APNinthSample ShortTwelve ShortNinthGrowth APSeventhData APSeventhBatch0 APSeventhBatch700 APSeventhBatch1400 APSeventhBatch2100 APSeventhCheck APSeventhSample APQuarter
build_a211384 APQuarterStrong ShortFreeNine ShortFreeResidue ShortFreeAnchor ShortFreeTen
build_a211384 ShortSevenGrowth ShortSevenNine ShortSevenThirtySix ShortSevenModulus ShortSevenFloor ShortSevenCost ShortSevenTwelve ShortSevenFirst ShortSevenMiddle ShortSevenSecond ShortSevenDescent
build_a211384 ShortBinary APPowerBest APPowerCut ShortSquareBase ShortSquareAll ShortSquareSmall ShortSquareDivisor ShortEveryCut
build_a211384 ShortLowerTerms ShortExactCut
build_a211384 ShortBinaryHigh ShortBinaryTwo UniversalSquareRise
build_a211384 ShortAnyJump
build_a211384 TripleTest TripleLocal TripleBarrier
build_a211384 OddTripleJoint OddTripleCoupled OddTripleGrowth
build_a211384 EvenTripleRows EvenTripleOverlap EvenTripleBand OddTripleEarlier
build_a211384 GrowthTripleSeeds GrowthTripleFloor GrowthTripleMonotone GrowthTripleCost GrowthTripleIntervals GrowthTripleOdd GrowthTripleEven GrowthTripleFive GrowthTripleMain
build_a211384 OddTripleBase OddTripleFar OddTripleWindow OddTripleWide GrowthTripleProducts GrowthTripleSmooth
build_a211384 TripleRatio TripleBalance TripleTight TripleCoprime TripleCancel TripleStrip TripleCharge TripleUnique
build_a211384 OddTripleOverlap OddTripleThree OddTripleSmall OddTripleAdditive OddTriplePairs OddTripleMain OddTripleRepeat OddTripleTen OddTripleAll OddTripleWeight OddTripleCharge OddTripleLines OddTripleBand OddTripleLog OddTripleShort OddTripleLow OddTripleMany OddTripleFew OddTripleQuantitative OddTripleGcd OddTripleUniform OddTripleGrid OddTripleBands OddTripleBulk
build_a211384 GrowthTripleWindow GrowthTripleGeometry GrowthTripleDichotomy GrowthTriplePair GrowthTripleDropBound GrowthTripleWeighted GrowthTripleCross GrowthTripleCrossBand EvenTripleThree EvenTripleTwice EvenTripleCarry EvenTripleBefore
build_a211384 OddTripleShift OddTripleVary OddTripleRatio OddTripleList OddTripleSet OddTripleFixed OddTripleCount OddTripleDensity OddTripleBinary OddTripleEither OddTripleThird GrowthTripleBinary GrowthTripleSevere GrowthTripleBinarySeed
build_a211384 GrowthTripleSmaller GrowthTripleBoth OddTripleFactor OddTripleSlots OddTripleFiveSlots OddTripleCrossings OddTripleBlocked OddTripleBinaryDensity OddTripleCertificate OddTripleCharts OddTripleChartLoss OddTripleChartGrowth OddTripleSmallDensity
build_a211384 GrowthTripleTwinPrime GrowthTripleTwinChain GrowthTripleTwinLoss
build_a211384 GrowthTripleAnchor GrowthTripleAnchorFour GrowthTripleAnchorShifts GrowthTripleAnchorChain GrowthTripleAnchorDescent
build_a211384 TripleSplit TripleSplitGrowth TripleSplitLarge TripleSplitGcd TripleSplitWindows TripleSplitUniform TripleSplitPrime
build_a211384 GrowthTripleHigh GrowthTripleHighDoubleCap GrowthTripleHighRank GrowthTripleHighTri GrowthTripleHighFloors GrowthTripleHighWindows GrowthTripleHighThree GrowthTripleHighCost GrowthTripleHighOdd GrowthTripleHighOddScale GrowthTripleHighCert GrowthTripleHighSmall GrowthTripleHighUniform TripleExactProduct TripleExactCoprime TripleHighBand TripleHighDescent GrowthTripleHighSize GrowthTripleHighRatio GrowthTripleHighWide GrowthTripleHighBoost
build_a211384 TripleHighWide
build_a211384 GrowthTripleHighWideSize GrowthTripleHighMiddle
build_a211384 MidShare MidChain
build_a211384 MidPeak Jump17 Jump17Ratio
build_a211384 Jump17Band Jump17Absolute Jump17First Jump17Greedy
build_a211384 MidGrid MidDiff MidBoxes MidLoss
build_a211384 Jump17Semi Jump17Sparse Jump17Most Jump17Short Jump17Wide Jump17Small Jump17Two Jump17Three
build_a211384 MidAPData MidAPBatch0 MidAPBatch800 MidAPBatch1600 MidAPBatch2400 MidAPBatch3200 MidAPBatch4000 MidAPBatch4800 MidAPBatch5600 MidAPBatch6400 MidAPBatch7200 MidAPCheck MidAPSample MidRatio MidPower MidRows MidLift
build_a211384 Jump17Fifth Jump17Top Jump17Rows
build_a211384 Jump17Before Jump17After Jump17Reset Jump17Cross Jump17Local Jump17Specific MidCeiling MidLadder MidLadderRows
build_a211384 MidOddWindows MidLongRows MidTwoRows MidCompactFour MidCompactCutoff MidBeyondThree MidTripleChain MidTripleNine MidTripleCutoff Odd17Slots Odd17Span Odd17Round Odd17Cost Odd17Range
build_a211384 MidLongSpan MidLongLinks MidLongFinish MidOddTransfer MidOddRows MidOddCosts Odd17Link Odd17Prices Odd17Big
build_a211384 Odd17Small Odd17SmallChain Odd17Short Odd17ShortPrices Odd17All
build_a211384 Jump17Third Jump17Count Jump17Both Jump17Isolated Jump17Box Jump17Narrow Jump17Reduction Jump17Four Jump17Joint
build_a211384 Jump17Odd Jump17Double
build_a211384 MidOddMore MidLargeRow MidOddNext MidOddLast Odd17Extend Odd17Row Odd17Bound
build_a211384 Jump17Cap Jump17Refine Jump17Precise Odd17HighRow Odd17High
build_a211384 Band18Table Band18Data Band18Sweep Band18Part0 Band18Part1 Band18Part2 Band18Part3
build_a211384 Band18Part4 Band18Part5 Band18Part6 Band18Part7 Band18Part8 Band18Part9
build_a211384 Band18Part10 Band18Part11 Band18Part12 Band18Part13 Band18Part14 Band18Part15
build_a211384 Band18Part16 Band18Part17 Band18Part18 Band18Part19 Band18Scanned Band18Digits
build_a211384 Band18Sum Band18Bounds Band18Charge Band18Cost Band18Grid Band18Tail Band18Count
build_a211384 Low18Binary Edge18Prime Edge18Supply Edge18Both
build_a211384 Dual18Base Dual18Cover Dual18Cycle Dual18Rows Dual18First Dual18Growth Dual18Cut
build_a211384 Dual18Bound Dual18Small Dual18Class Dual18Pass Dual18Six Dual18Triad Dual18Seven
build_a211384 Dual18Result Dual18Ladder Dual18Sharp
build_a211384 Low18Powers Low18Nine Edge18Joint Edge18Cross Dual18Weights Dual18Previous
build_a211384 Dual18Triple
build_a211384 Dual18Sieve Dual18Anchor Dual18Groups Dual18Run Dual18Doubled Dual18Test Dual18Both
build_a211384 Six18Table Six18Data Six18Sweep Six18Part0 Six18Part1 Six18Part2 Six18Part3
build_a211384 Six18Part4 Six18Part5 Six18Part6 Six18Part7 Six18Part8 Six18Part9 Six18Part10
build_a211384 Six18Part11 Six18Part12 Six18Part13 Six18Part14 Six18Part15 Six18Part16 Six18Part17
build_a211384 Six18Part18 Six18Part19 Six18Part20 Six18Part21 Six18Part22 Six18Part23 Six18Part24
build_a211384 Six18Part25 Six18Part26 Six18Part27 Six18Part28 Six18Part29 Six18Part30 Six18Part31
build_a211384 Six18Part32 Six18Part33 Six18Part34 Six18Part35 Six18Part36 Six18Part37 Six18Part38
build_a211384 Six18Part39 Six18Part40 Six18Part41 Six18Part42 Six18Part43 Six18Part44 Six18Part45
build_a211384 Six18Part46 Six18Part47 Six18Part48 Six18Part49 Six18Part50 Six18Part51 Six18Part52
build_a211384 Six18Part53 Six18Part54 Six18Part55 Six18Part56 Six18Part57 Six18Part58 Six18Part59
build_a211384 Six18Scanned Six18Bounds Six18Grid Six18Tail Six18Count Edge18Interior Edge18Ratio
build_a211384 Edge18Ten Low18Rotate Low18Seven Low18Gap Low18Sixth Edge18Odd Edge18Semi
build_a211384 Low18Short Low18Semi Low18Pattern Low18Sixteen Edge18Larger Edge18Seven Edge18Front
build_a211384 Low18Blocked Edge18Verified
build_a211384 Dual18Window Dual18Shift Dual18Binary Dual18Outcome Dual18Div Dual18Big Dual18Prod
build_a211384 Edge18Space Edge18Close Edge18Sparse
build_a211384 Dual18Bridge Dual18Scale Dual18Broad Dual18Aggregate Dual18Split Dual18Floor
build_a211384 Dual18Power Dual18Extra Dual18Recovery Dual18Strong Dual18Strict Dual18Ninety
build_a211384 Dual18Generic Dual18Prior Dual18Exact Dual18Contract Dual18Pair Dual18Free
build_a211384 Dual18Nine Dual18Odd Dual18Finish Dual18Semi Dual18High Dual18Left Dual18Joint
build_a211384 Dual18Next Dual18Last Edge18InteriorPair Edge18Composite Edge18LargerPair
build_a211384 Edge18Reverse
build_a211384 Edge18BaseRange Edge18RatioPair Edge18Local Edge18Repeated Edge18FullRange
build_a211384 Edge18Least
build_a211384 Dyn19Prime Dyn19Cert0 Dyn19Cert1 Dyn19Cert2 Dyn19Cert3 Dyn19Cert4 Dyn19Cert5
build_a211384 Dyn19Cert6 Dyn19Cert7 Dyn19Growth Dyn19Fit Dyn19Link Dyn19Shift Dyn19Cover
build_a211384 Dyn19Adjacent Dyn19Strict
build_a211384 Reflect19Stride Reflect19Tight Reflect19Pair Reflect19Power Reflect19Strip
build_a211384 Reflect19Marker Reflect19Chains Reflect19Cover Reflect19Relative Reflect19Count
build_a211384 Reflect19Alternatives Reflect19Progression
build_a211384 Offset19Det Offset19Steady Offset19Pair Offset19Descent Offset19CRT Offset19Family
build_a211384 Offset19Small Offset19Mixed Offset19Round Offset19Triple
build_a211384 Bit19Vector Bit19Data Bit19Batch Bit19Digit Bit19Row Bit19Sum Bit19Charge Bit19Cost
build_a211384 Bit19Bounds Bit19Span Bit19Read Bit19Mask Bit19Start Bit19Grid Bit19Upper Bit19Tail
build_a211384 Bit19Count Bit19Part15 Bit19Part100 Bit19Part108 Bit19Part151 Bit19Part292
build_a211384 Bit19Part532 Bit19Part772 Bit19Part1012 Bit19Part1252 Bit19Part1492 Bit19Part1732
build_a211384 Bit19Part1972 Bit19Part2212 Bit19Part2452 Bit19Part2692 Bit19Part2839 Bit19Part3079
build_a211384 Bit19Part3319 Bit19Part3559 Bit19Part3799 Bit19Part4039 Bit19Part4279 Bit19Part4519
build_a211384 Bit19Part4759 Bit19Part4999 Bit19Part5239 Bit19Part5479 Bit19Part5719 Bit19Part5959
build_a211384 Bit19Scanned
build_a211384 Reflect19Residue Reflect19Composite Bit19Power Bit19Tests Reflect19Power49
build_a211384 Reflect19Small49 Reflect19Sharp49 Bit19Small Bit19Unique Bit19Classify Bit19Gains
build_a211384 Bit19Local Bit19Thirteen Bit19Cover Bit19Verified
build_a211384 Dyn19Jumps Dyn19Rebound Dyn19Root Bit19After Bit19Log Bit19LogPrimes
build_a211384 Bit19Compensation Bit19PrimeCap Bit19Squares Bit19Interior Bit19OddTop
build_a211384 Reflect19Previous Reflect19PreviousJump Reflect19Exclusion Reflect19Split
build_a211384 Reflect19PrimeGap Reflect19EdgeModulus Reflect19UnitGrowth Reflect19EdgeRow
build_a211384 Reflect19EdgeMultiplier Reflect19Budget Reflect19Comparable Reflect19Lcm
build_a211384 Reflect19EdgeGain Reflect19Common
build_a211384 AP19Table AP19Sum AP19Charge AP19Cost AP19Data AP19Bounds AP19Rate AP19Sweep
build_a211384 AP19Grid AP19Tail AP19Count AP19Rise AP19Part0 AP19Part1 AP19Part2 AP19Part3
build_a211384 AP19Part4 AP19Part5 AP19Part6 AP19Part7 AP19Part8 AP19Part9 AP19Part10 AP19Part11
build_a211384 AP19Part12 AP19Part13 AP19Part14 AP19Part15 AP19Part16 AP19Part17 AP19Part18
build_a211384 AP19Part19 AP19Part20 AP19Part21 AP19Part22 AP19Part23 AP19Part24 AP19Part25
build_a211384 AP19Part26 AP19Part27 AP19Part28 AP19Part29 AP19Part30 AP19Part31 AP19Part32
build_a211384 AP19Part33 AP19Part34 AP19Part35 AP19Part36 AP19Part37 AP19Part38 AP19Part39
build_a211384 AP19Part40 AP19Part41 AP19Part42 AP19Part43 AP19Part44 AP19Part45 AP19Part46
build_a211384 AP19Part47 AP19Part48 AP19Part49 AP19Part50 AP19Part51 AP19Scanned Offset19At64
build_a211384 Bit19Quadratic Bit19Rows Bit19Divisors Bit19Falls Bit19Joint Bit19Lift Bit19Three
build_a211384 Dyn19AllFit Dyn19AllLink Dyn19AllShift Dyn19AllCover Dyn19AllAdjacent
build_a211384 Dyn19AllStrict Dyn19All AP19Verified
build_a211384 Reflect19Joint Reflect19Alignments Reflect19Window Reflect19Upper Reflect19Lower
build_a211384 Reflect19Endpoints
build_a211384 Dyn19SixtyFour Dyn19NinetySix Dyn19Cut Dyn19Census Offset19Sieve Offset19Sift
build_a211384 Dyn19Joint Dyn19Patterns Dyn19Rough Offset19Changes Offset19TripleShift
build_a211384 Bit19Dichotomy
build_a211384 Dyn19Short Offset19Shifted Offset19Rough Offset19Result Reflect19Adjacent
build_a211384 Reflect19Rows Reflect19Stair Reflect19Charge Reflect19Fall Reflect19FallCases
build_a211384 Reflect19Divisor Offset19EvenHits Offset19Promotion Offset19At128
build_a211384 Dyn19Tail Dyn19Single Dyn19Five Dyn19Shifts Offset19Tail Offset19SevenPlus
build_a211384 Reflect19Through101
build_a211384 Bit19Uncovered Bit19Reach Bit19Routes Bit19PairRows Bit19Retained Bit19Largest
build_a211384 Bit19Hub Bit19Preserve
build_a211384 Track20Peel Track20Stack Odd20Core Odd20Parity Odd20Spread Odd20Growth Odd20Hub
build_a211384 Odd20Circuit Odd20Wide Odd20Cover Odd20Merge
build_a211384 Aligned20Grid Aligned20Even Aligned20Flat Aligned20Cap Aligned20Cross
build_a211384 Aligned20Rectangle Aligned20Binary Aligned20Factors Aligned20Square
build_a211384 Aligned20Residue Aligned20Localized Aligned20Internal
build_a211384 Direct20Gap Direct20Bridge Direct20Drop Direct20Three Direct20Stair Direct20Block
build_a211384 Direct20Long Direct20Align Direct20Split Direct20Binary Direct20Witness
build_a211384 Direct20Record
build_a211384 Track20Square Track20Cone Track20Before Track20Last Track20Sides Track20Eight
build_a211384 Track20Distinct Track20Split Track20TwentyFour Track20Exponent
build_a211384 Direct21Shared Direct21Half Direct21Record Direct21Windows Direct21Det
build_a211384 Direct21Bounds Direct21Triple Direct21Ratio Direct21Local Direct21Actual
build_a211384 Direct21Rigid Odd21Core Odd21Large Odd21Endpoint Odd21Chain Odd21Grid Odd21Pair
build_a211384 Aligned21Lift Aligned21Prefix Aligned21Reverse Aligned21Costs Aligned21Charge
build_a211384 Aligned21Prime Aligned21Round Aligned21Binary Aligned21Descent Aligned21Congruence
build_a211384 Aligned21Test Track20Barrier Track20Replace Track20Reverse Track20Decide
build_a211384 Track20Integral Track20Weight Track20Sharp
build_a211384 Direct22Divisor Direct22Normalize Direct22Earlier Direct22Power Track20Shared
build_a211384 Track20Cascade Track20Transmit Track20Nested Track20Second Track20Interior
build_a211384 Track20Double Track20Gap Track20Step
build_a211384 Aligned22Power Aligned22Side Aligned22Index Aligned22Lower Aligned22Square
build_a211384 Aligned22Prime Aligned22Both Aligned22Sharp Aligned22Base Aligned22Smooth Odd22Core
build_a211384 Odd22Split Odd22Pair Track20Third Track20OddPower Track20General Track20Common
build_a211384 Track20Shift Track20Unpaired Track20Prior Track20PrimeWeight Track20Half
build_a211384 Aligned23Split Aligned23Scale Aligned23Lattice Aligned23Final Aligned23Block
build_a211384 Aligned23Phase181 Aligned23Phase193 Aligned23Bound Odd23Core Odd23Gain Odd23Split
build_a211384 Odd23Box Odd23Rise Direct23Grid Direct23Descent Direct23Canonical Direct23Reduce
build_a211384 Direct23Shift Direct23Flat Direct23Least Track20Remainder Track20SquareJump
build_a211384 Track20Block Track20BlockMod Track20SquareHalf Track20DivisorTest Track20Cofactor
build_a211384 Track20Root Track20ChainLoss Track20ChainTest
build_a211384 Aligned24Force Aligned24Path Aligned24First Aligned24Transfer Aligned24Further
build_a211384 Aligned24Through461 Aligned24Residue Aligned24Next Aligned24Filter Aligned24Pair
build_a211384 Aligned24Three Aligned24Sieve Aligned24Last Aligned24Range Aligned24Lift
build_a211384 Aligned24Census Aligned24Close Aligned24Finish Aligned24Minimum Track20StrictChain
build_a211384 Track20Cube Track20CubeLeft Track20CubePass Track20ParityProduct Track20AllPairs
build_a211384 Track20GrowthPower Track20ListGain
build_a211384 Odd24Core Odd24Bound Odd24Triple Odd24Cap Odd24First Odd24All Odd24Scale
build_a211384 Direct24Anchor Direct24Scale Direct24Unit Direct24Single Direct24Large
build_a211384 Direct24Overshoot Direct24Cancel Direct24Pair Track20First Track20Loss Track20Row
build_a211384 Track20Rise Track20Balance Track20Recover
build_a211384 Odd25Base Odd25Cube Odd25Transfer Odd25Choice Odd25Side Odd25Family Odd25Strength
build_a211384 Direct25Prime Direct25Power Direct25Twin Direct25Square Direct25Nine Track20Five
build_a211384 Track20NoNine Track20Orbit Track20Alternating Track20BlockIff Track20Period
build_a211384 Track20Subperiod Track20SplitPower Track20CofactorSize Track20FloorPower
build_a211384 Track20DropOnly Track20Ratio Track20ExponentsTwo Track20ExactTwo
build_a211384 Track20Fermat Track20PrimeOrder Track20PrimeSquareOrder Track20BitFloor
build_a211384 Track20BitParts Track20BitJump Track20BitQuotient Track20BitPair Track20BitScan
build_a211384 Track20BitRough Track20ShortBlock Track20BlockData Track20BlockThree
build_a211384 Track20BlockCommon Track20BlockPowerTwo Track20BlockStrict Track20BlockGcd
build_a211384 Track20BlockExact Track20BlockFactor Track20BlockPrime Track20ShortGap
build_a211384 Track20ShortGapBound Track20ShortSplit Track20ShortControl Track20ShortScale
build_a211384 Track20ShortBinary Track20ShortPair Track20BlockSuccessor Track20BlockWindow
build_a211384 Track20ShortModuli
build_a211384 Track20FirstMargin Track20FirstFull Track20FirstThreshold Track20FirstStep
build_a211384 Track20FirstOther Track20FirstAsym Track20FirstWindow Track20FirstAcross
build_a211384 Track20FirstRight Track20FirstOverlap Track20FirstNext Track20FirstRounded
build_a211384 Track20FirstSqueeze Track20FirstFit Track20FirstBoth Track20FirstTwo
build_a211384 Track20FirstScale Track20FirstUniversal Track20FirstRecord
build_a211384 Track20FirstDilation Track20FirstBoxes Track20FirstBand2 Track20FirstBand3
build_a211384 Track20FirstBand5 Track20FirstSeven Track20FirstCeiling Track20FirstFloor
build_a211384 Track20FirstLarge Track20FirstEnd Track20FirstMinimum Track20FirstOuter
build_a211384 Track20FirstExtended2 Track20FirstExtended3 Track20FirstExtended5
build_a211384 Track20FirstOuterSeven Track20FirstProduct
build_a211384 Track20ShortIdentity Track20ShortSide Track20ShortQuarter Track20ShortBits
build_a211384 Track20ShortPower Track20ShortReduce Track20ShortSize Track20ShortImprove
build_a211384 Track20ShortUpper Track20ShortLargeMod Track20ShortLargeSize Track20ShortLargePower
build_a211384 Track20ShortExact Track20ShortDivisor Track20ShortCombine Track20ShortExponent
build_a211384 Track20HalfRow Track20HalfCost Track20HalfSquare Track20FirstCrossLast
build_a211384 Track20FirstCrossWeight Track20FirstCrossBinary Track20FirstCrossMax
build_a211384 Track20FirstCrossSquare Track20FirstCrossShape Track20FifthMod Track20FifthReduce
build_a211384 Track20FifthBounds Track20FifthLeft Track20FifthRight Track20FifthPower
build_a211384 Track20FifthDrop Track20FifthExponent
build_a211384 Track20FirstCrossRatio Track20FirstCrossCheck Track20FirstCrossBound
build_a211384 Track20FirstCrossHigh Track20FirstCrossHighCap Track20FirstCrossComplete
build_a211384 Track20LargerSeed Track20LargerTriple Track20LargerArity Track20LargerMod
build_a211384 Track20LargerBase Track20LargerFour Track20LargerOdd Track20LargerTriSeed
build_a211384 Track20LargerTriArity Track20LargerTriMod Track20LargerAll
build_a211384 Track20EighthData Track20EighthRightEq Track20EighthRightSize Track20EighthRight
build_a211384 Track20EighthLeftEq Track20EighthLeftMod Track20EighthLeftScale
build_a211384 Track20EighthLeftSplit Track20EighthLeftEnd Track20EighthBound Track20EighthSigns
build_a211384 Track20EighthSmall Track20EighthLarge Track20EighthExponent Track20CubicRightSize
build_a211384 Track20CubicRight Track20CubicParity Track20CubicLeft Track20CubicBound
build_a211384 Track20CubicSmall Track20CubicLarge Track20CubicExponent
build_a211384 Track20Width Track20WidthDivisor Track20WidthStrip Track20WidthReduce
build_a211384 Track20WidthKeep Track20WidthBoth Track20WidthLocal
build_a211384 Track20WidthSide Track20WidthCut
build_a211384 Track21Strict Track21Scale
build_a211384 Track21Size Track21Cofactor Track21Span Track21Exclude
build_a211384 Track21GcdCore Track21GcdJoint Track21GcdRow Track21GcdLocal Track21GcdBound Track21GcdReduction Track21GcdExact
build_a211384 Track21Compare Track21Range2 Track21Range3 Track21Range5 Track21Range7 Track21Far
build_a211384 Track21CrossPrice Track21CrossOdd Track21CrossEven Track21CrossPrime Track21CrossTwin
build_a211384 Track21GcdAligned Track21GcdCorner Track21GcdUniversal Track21GcdBinary
build_a211384 Track21Grid Track21Narrow
build_a211384 Track21Interior Track21InteriorRound Track21InteriorSum Track21InteriorCube Track21InteriorStep
build_a211384 Track21CrossGeneral Track21CrossSmall Track21CrossLoss Track21CrossDyadic Track21CrossShared
build_a211384 Track21InteriorSquare Track21GcdInner Track21GcdOddCore Track21GcdOddMarks Track21GcdOddNext
build_a211384 Track21Floor Track21FloorBound Track21ThreeScale Track21ThreeBefore Track21FloorPair
build_a211384 Track21GcdRecover Track21GcdInternal Track21InteriorBinary Track21InteriorDyadic Track21ThreeCost
build_a211384 Track21CoreFar Track21InteriorPlateau Track21GcdBefore Track21ThreeBinary
build_a211384 Track21GcdPure Track21InteriorOddPart Track21InteriorLast Track21PrimePrior Track21ThreeRepeat
build_a211384 Track21GcdFermat Track21GcdSieve Track21InteriorSplit Track21InteriorChain Track21ThreeCube Track21ThreeCubeGap Track21ThreeCubeStrong Track21ThreeCubeChain Track21ThreeCubeResidue
build_a211384 Track21GridSquare Track21GcdGap Track21GcdWindow Track21GcdReduce Track21InteriorGeneral Track21InteriorMixed Track21InteriorFull Track21InteriorPower Track21TripleTransfer
build_a211384 Track21TripleFar Track21TripleFloor Track21TripleDivisor Track21InteriorTwo Track21InteriorTwoFar Track21GridTwice
build_a211384 Track21UnitTransfer Track21TripleCap Track21TripleProduct Track21GcdAntitone Track21GcdBand Track21InteriorClass Track21InteriorFraction Track21InteriorEvenFar
build_a211384 Track21TripleBand Track21TriplePair Track21TripleResidue Track21TripleMixed Track21TripleImprove Track21TripleShort Track21OddBox Track21QuadSeed Track21QuadFloor Track21QuadPrime Track21QuadHalf Track21QuadAdvance Track21QuadShift Track21QuadWidth Track21GcdFar Track21GcdFourth Track21GcdFifth
build_a211384 Track21TripleSandwich Track21TripleCover Track21TripleSupport Track21TripleOrigin Track21TripleLarge Track21TripleDilation Track21TriplePower Track21TripleAdvance Track21TripleRepeated Track21TripleShift
build_a211384 Track21GcdBetween Track21GcdEndpoint Track21GcdInside Track21GcdBreadth Track21GcdShift Track21InteriorWide Track21InteriorWideUpper Track21InteriorWideEdge Track21InteriorWideBound Track21InteriorThreeCap Track21InteriorThreeFlat Track21InteriorThreeMod
build_a211384 Track21Ratio Track21RatioSide Track21RatioThree Track21RatioTwice Track21RatioModuli Track21RatioSkip Track21RatioCrossed
build_a211384 Track21TripleBoost Track21TripleBoostFloor Track21TripleThreeLong Track21TripleFourScale Track21TripleFourFloor Track21TripleSmallPrimes Track21TripleOffset Track21TripleOffsetList Track21TripleOffsetFour Track21TripleSquare
build_a211384 Track21GcdShared Track21GcdOddPair Track21GcdMulti Track21GcdRidge Track21GcdTwin Track21InteriorHalving Track21InteriorHalvingPower Track21InteriorHalvingTable Track21InteriorHalvingBound
build_a211384 Track21RatioCut Track21RatioNext Track21RatioBracket Track21RatioPair Track21RatioOdd Track21RatioSupport
build_a211384 Track21TripleLastEdges Track21TripleLast Track21TripleFiveScale Track21InteriorFactorTable Track21InteriorFactorCert Track21InteriorFactorSmall
build_a211384 Track21GcdReach Track21GcdTop Track21GcdTopExact Track21GcdTopDelete Track21GcdTopSide Track21GcdTopBracket Track21InteriorFactorLast
build_a211384 Track21TripleEleven Track21TripleFit Track21TripleTernary Track21TripleAllPowers Track21TriplePrimePower Track21TripleOddList Track21TripleSeven Track21TriplePowerFinal Track21TripleWideFive
build_a211384 Track21RatioPower Track21RatioSquare Track21RatioSquareLower Track21RatioSquareEnd Track21RatioSquareOuter Track21RatioSquareInner Track21RatioSquareFar
build_a211384 Track21GcdTopLoss Track21GcdWindowLoss Track21GcdWindowExact Track21GcdTopFinite Track21TripleMillionFive
build_a211384 Track21GcdBinaryPower Track21GcdBaseRatio Track21GcdNarrowLoss Track21GcdPaired
build_a211384 Track21RatioResidue Track21RatioCeiling Track21RatioFits Track21RatioStep Track21RatioResidual
build_a211384 ProngNinth ProngScan
python3 "$src/prong211384.py" "$cert"
check_greedy_data ProngBatch{00..24} ProngComplete
build_a211384 ProngConclusion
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
