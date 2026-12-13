# Growth at a square using four primes at a variable scale

This paper argument treats a range of scales. The finite implication is
in [ExactScale](A211384ExactScale.lean). A Lean proof at one growing
scale gives the second displayed conclusion and its unit-step consequence
in [BoxConclusion](A211384BoxConclusion.lean). The estimate for the whole
range with the precise exponents below is a separate claim.

Write \(a\) for A211384 and, for any positive integer \(p\), put
\[
 X=a(p),\qquad A=a(p^2),\qquad W=A-a(p^2-p).
\]
For all sufficiently large \(p\), simultaneously for every integer
\(2\le k\le p^{1/400}\), we have
\[
             A>a(kp)^2\qquad\text{or}\qquad W>a(kp).       \tag{1}
\]
In particular, for each fixed \(D>0\), eventually
\[
             A>p^{2D}X^2\qquad\text{or}\qquad W>p^D X.    \tag{2}
\]
If \(p\) is prime, \(A=a(p^2-1)+1\), and \(W=X\), write
\(A=X((X-1)H+1)\). Then for every fixed \(D>0\), eventually \(H>p^D\).
This leaves open the possibility of such unit steps with very large
\(H\), as well as the case \(W\ge X^2\).

## A uniform prime estimate

Set \(N=kp\) and \(e(z)=\exp(2\pi i z)\). For fixed \(0<b<c\) and
every integer \(h\) with \(1\le |h|\le N^{1/80}\), we claim
\[
  \left|\sum_{bN<n\le cN}\Lambda(n)e(hp^2/n)\right|
        \ll_{b,c} N^{197/200}(\log N)^2 .                 \tag{3}
\]
Here \(\Lambda\) is the von Mangoldt function. We give the changes
to the proof in [Section 1 of the prime-box argument](A211384PrimeBoxes.md).
The phase is now \((h/k^2)N^2/n\), so a lower bound for its scale
also matters.

For \(M\gg\sqrt N\), a fixed \(C>1\), and any interval in \([M,CM]\),
the reciprocal sum over its integers satisfies
\[
 \left|\sum_m e(\Theta/m)\right|\ll M N^{-1/20}
 \quad\text{if}\quad
 N^{-1/200}\ll T=|\Theta|/M^2\ll N^{17/80}.              \tag{4}
\]
To check this, take \(\Theta>0\) by conjugation, and use blocks of
length \(J=\lfloor N^{1/10}\rfloor\) with tolerance \(\delta=N^{-1/20}\).
At a block start \(m\) with \(\Theta/m^2\) at distance at least
\(\delta\) from the integers, the identity
\[
 \Theta/(m+j)=\Theta/m-\Theta j/m^2+\Theta j^2/(m^2(m+j))
\]
and the geometric sum formula give a bound \(O(1/\delta+J^3 T/M)\).
If \(T<1/2\), every start qualifies since \(T/C^2>\delta\) eventually.
Otherwise the exceptional starts lie in \(O(1+T)\) intervals of
length \(O(\delta M/T)\) by the derivative of \(\Theta/m^2\).
The starts are \(J\) apart. Including an incomplete block, the total
bound is
\[
 O\left(J+M/(J\delta)+J^2T+
    \mathbf 1_{T\ge1/2}(1+T)(J+\delta M/T)\right).
\]
Here \(J^2T\ll N^{33/80}\), whereas \(M N^{-1/20}\gg N^{36/80}\).
Each other term is also \(O(M N^{-1/20})\), proving (4).

Use Vaughan's identity as in that section, with
\(U=\lfloor N^{1/10}\rfloor\). In the two sums with restricted
product \(d\le U^2\), the inner scale is \(M=bN/d\) and
\[
 T\asymp |h|d/k^2.
\]
Since \(k^2\le N^{1/200}\) and \(|h|d\le N^{1/80+1/5}=N^{17/80}\),
(4) applies on every subinterval. Summation over \(d\), including
partial summation for a logarithmic weight, costs in total
\(O(N^{19/20}(\log N)^2)\).

In the bilinear sum use dyadic ranges \(m\asymp M,n\asymp R\)
with \(M\ge R\gg N^{1/10}\) and \(MR\asymp N\). The coefficients
are \(O(N^{1/200})\) by the divisor bound. Split the \(n\)-range
into pieces of length \(L=\lfloor N^{1/20}\rfloor\). After
Cauchy–Schwarz in \(m\), two distinct indices \(n,n'\) in one
piece give
\[
 \Theta=hp^2(1/n-1/n'),\qquad
 T\asymp |h|\,|n-n'|/k^2.
\]
Thus \(N^{-1/200}\ll T\ll N^{1/80+1/20}\), and the two product
conditions restrict \(m\) to one interval. Using (4) off the
diagonal and the trivial bound on the diagonal, the square of the
sum on one piece is
\[
 O\big(N^{4/200} M^2(L+L^2N^{-1/20})\big).
\]
Summing the square roots over \(O(R/L)\) pieces gives
\(O(N^{1+2/200-1/40})=O(N^{197/200})\) per rectangle.
The \(O((\log N)^2)\) rectangles give (3).

## Choosing the four primes

Use coordinates
\[
       x=s/N,\qquad y=k(p^2\bmod s)/p=k^2 x\,\{p^2/s\}.
\]
We require one prime \(s\) in each of the following open rectangles.

| Prime | \(x\) | \(y\) |
| --- | --- | --- |
| \(t\) | \((1,1.1)\) | \((.04,.09)\) |
| \(u\) | \((2.2,2.3)\) | \((.70,.75)\) |
| \(v\) | \((2.2,2.3)\) | \((.33,.40)\) |
| \(w\) | \((2.2,2.3)\) | \((.01,.03)\) |

For one row, choose fixed \([b,c]\) inside the first interval and
fixed \(0<\eta<\alpha\) with \(\alpha+\eta<1\) so that
\(xz\) belongs to the second interval for
\(x\in[b,c]\), \(z\in(\alpha-\eta,\alpha+\eta)\).
Such choices follow by continuity at the ratio of the two midpoints.
We want \(\{p^2/s\}\) within \(\eta/k^2\) of \(\alpha/k^2\).
This arc stays inside \((0,1)\).

Take \(F_Q(z)=Q^{-1}|\sum_{j=0}^{Q-1}e(jz)|^2\) with
\(Q=\lfloor N^{1/80}\rfloor\). The constant coefficient is one
and all coefficients are bounded by one. Thus (3) and the ordinary
prime number theorem give
\[
 \sum_{bN<n\le cN}\Lambda(n)F_Q(p^2/n-\alpha/k^2)
     =(c-b)N+o(N),
\]
since \(Q N^{197/200}(\log N)^2\ll N^{399/400}(\log N)^2=o(N)\).
Outside the arc the geometric sum formula bounds \(F_Q\) by
\(O_\eta(k^4/Q)=O_\eta(N^{-1/400})\).
Prime powers of exponent at least two contribute at most
\(O(Q\sqrt N(\log N)^2)=o(N)\), since \(F_Q\le Q\).
Consequently there is a prime in the requested box. All estimates
are uniform over the stated range of \(k\), and there are only four
fixed rows. No estimate for primes in short intervals is needed.

## Consequences for the sequence

These primes meet the hypotheses of A211384ExactScale.boxes.
Since \(100k\le p\) eventually, taking \(B=a(kp)\) proves (1).
For clarity, the argument compares intervals between \(i(s-1)\)
and \(is\), with \(i=\lfloor p^2/s\rfloor\). If \(A\le B^2\)
and \(W\le B\), the increase on each such interval is exactly
\(a(is)/a(s)\). The three intervals from \(u,v,w\) cover the one
from \(t\) with strict overlap. Each costs at most a third of the
increase for \(t\) since \(s\ge 2t\) and \(a(2t)\ge3a(t)\) for
an odd prime \(t\). Strict increase then gives a contradiction.

Take \(k=\lfloor p^{1/400}\rfloor\). For any fixed \(D>0\), choose an
integer \(r>400D\). SuperGrowth.fivefold gives
\(a(5n)>5^r a(n)\) for every sufficiently large \(n\).
For \(j=\lfloor\log_5 k\rfloor\), iteration starting at \(p\) yields
\[
   a(kp)\ge a(5^j p)\ge 5^{jr} X>(k/5)^r X>p^D X
\]
eventually. This proves (2). In particular \(A=X^2\) at an odd
prime would force \(W=X\) by divisibility at \(p(p-1)\), which
contradicts (2) for large \(p\).

Finally, at a unit step at the square of an odd prime, the identities
from [A211384SquareInterval.lean](A211384SquareInterval.lean) give
\(H\ge1\), \(A=X((X-1)H+1)\), and either \(W=X\) or \(W\ge X^2\).
When \(W=X\), (1) forces \(H X^2\ge A>a(kp)^2\). Thus
\(H>(a(kp)/X)^2\), which exceeds every fixed power of \(p\)
by the same iteration.
