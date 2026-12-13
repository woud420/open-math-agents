# Growth at square indices in A211384 from primes in prescribed intervals

This is a proposed mathematical proof. The estimate for primes in Section 1
is a paper argument. A separate Lean result, A211384Reverse.four_boxes,
checks the finite implication in Section 2. Section 3 gives a stronger
argument when the final interval has bounded width relative to the term
at its square root.

Write \(a\) for A211384. We use strict increase, divisibility
\(d\mid n\Rightarrow a(d)\mid a(n)\), and the unit increment
\(a(t)=a(t-1)+1\) at each odd prime \(t\). We also use the following
growth result from SuperGrowth.above_two in A211384Super.lean.
For each fixed \(C>0\) and each rational \(\lambda>2\),
\(a(\lfloor\lambda p\rfloor)>Ca(p)\) for all sufficiently large
integers \(p\). This follows by applying the lemma at any fixed rational
scale strictly between 2 and \(\lambda\).

The main conclusions are

* For every sufficiently large prime \(p\), \(a(p^2)>a(p)^2\).
* Fix a positive integer \(K\). For every sufficiently large integer
  \(p\), at least one of \(a(p^2)>K a(p)^2\) and
  \(a(p^2)-a(p^2-p)>K a(p)\) holds.

These assertions concern the size of the term and of a whole interval.
A unit increment at its last index is still possible under these bounds.

## 1. Primes in a box

**Lemma.** Fix an open rectangle \(I\times J\) that contains a point
\((x,y)\) with \(0<y<x\). For every sufficiently large integer \(P\),
there is a prime \(t\) such that
\[
 \left(t/P,\ (P^2\bmod t)/P\right)\in I\times J.
\]

We give the estimates here to specify exactly which distribution of
primes is needed. We use the ordinary prime number theorem in the form
\(\sum_{n\le z}\Lambda(n)\sim z\), where \(\Lambda\) is the von Mangoldt
function. No estimate for primes in short intervals is required.

Write \(e(z)=\exp(2\pi i z)\). For any fixed \(0<b<c\) and nonzero
integer \(h\), we will show
\[
 \sum_{bP<n\le cP}\Lambda(n)e(hP^2/n)=o(P).                 \tag{1}
\]
All implied constants may depend on \(b,c,h\).

### An elementary estimate for reciprocal phases

Let \(M\gg P^{1/2}\), let \(D\) be fixed, and let \(\mathcal I\)
be any interval in \([M,DM]\). Suppose
\(1\ll |\Theta|/M^2\ll P^{1/5}\). Then
\[
 \left|\sum_{m\in\mathcal I\cap\mathbb Z}e(\Theta/m)\right|
 \ll M P^{-1/20}.                                         \tag{2}
\]

By conjugation take \(\Theta>0\). Use consecutive blocks of length
\(J_0=\lfloor P^{1/10}\rfloor\) and discard a last incomplete block
at a cost of at most \(J_0\). For a block starting at \(m\),
\[
 \frac{\Theta}{m+j}=\frac{\Theta}{m}
     -\frac{\Theta j}{m^2}+\frac{\Theta j^2}{m^2(m+j)}.
\]
If \(\Theta/m^2\) has distance at least \(\delta=P^{-1/20}\) from
the integers, summing the geometric progression and using
\(|e(u)-e(v)|\le 2\pi |u-v|\) bounds the block by
\(O(1/\delta+J_0^3\Theta/M^3)\).

Put \(T=\Theta/M^2\). The other block starts belong to \(O(1+T)\)
intervals of lengths \(O(\delta M/T)\). Indeed, for \(M\le m<n\le DM\)
the difference \(\Theta/m^2-\Theta/n^2\) is at least a positive
constant times \(T(n-m)/M\). Starts are spaced by \(J_0\). Thus the
total sum in absolute value is at most a constant times
\[
 J_0+\frac{M}{J_0\delta}+J_0^2T
       +(1+T)(J_0+\delta M/T).
\]
This proves (2) with room to spare.

### Decomposition of the prime sum

For arithmetic functions use \(*\) for Dirichlet convolution and
subscripts \(\le U,>U\) for restrictions of support. With
\(U=\lfloor P^{1/10}\rfloor\), the identities
\(\mu*1=\mathbf 1_{\{1\}}\) and \(1*\Lambda=\log\) give Vaughan's identity
\[
 \Lambda=\Lambda_{\le U}+\mu_{\le U}*\log
   -\mu_{\le U}*1*\Lambda_{\le U}
   +\mu_{>U}*1*\Lambda_{>U}.
\]
For example, expand \(\mu_{>U}*1=\mathbf 1_{\{1\}}-\mu_{\le U}*1\)
in the last term and cancel. The first term vanishes on \((bP,cP]\)
for large \(P\).

In the next two terms fix the product \(d\) of the restricted indices.
Then \(d\le U^2\), and the inner sum is over \(m\asymp P/d\) with phase
\(\Theta/m\) for \(\Theta=hP^2/d\). Here \(M=bP/d\) and
\(|\Theta|/M^2\asymp d\). Estimate (2) applies to all subintervals.
Partial summation costs \(O(\log P)\) for a possible factor \(\log m\).
The coefficients at \(d\) have magnitude at most \(1\) or
\(\sum_{j\mid d}\Lambda(j)=\log d\), respectively. Summing \(1/d\)
gives \(O(P^{1-1/20}(\log P)^2)\) in total.

For the last term, write \(mn\) for the product of the index of
\(\mu_{>U}*1\) and that of \(\Lambda_{>U}\). Both exceed \(U\).
Use \(O((\log P)^2)\) dyadic rectangles, interchanging variables and
coefficients if necessary, so \(m\in[M,2M)\), \(n\in[N,2N)\),
\(M\ge N\gg P^{1/10}\), and \(MN\asymp P\).
The coefficients \(\alpha_m,\beta_n\) have absolute values
\(O_\epsilon(P^\epsilon)\) for any fixed \(\epsilon>0\). For the first
coefficient use the divisor bound, obtained by multiplying
\(j+1\le q^{\epsilon j}\) over primes \(q\ge2^{1/\epsilon}\)
and allowing a constant for each of the finitely many smaller primes.
For the other coefficient use \(\Lambda(n)\le\log n\).

Partition the \(n\)-range into consecutive pieces of length at most
\(L=\lfloor P^{1/20}\rfloor\). On each piece apply Cauchy–Schwarz in
\(m\), then expand the square of the inner \(n\)-sum. For \(n\ne n'\)
the remaining \(m\)-sum has phase
\(\Theta/m\) with
\(\Theta=hP^2(1/n-1/n')\).
The two conditions \(bP<mn,mn'\le cP\) restrict \(m\) to an interval,
and \(|\Theta|/M^2\asymp |n-n'|\in[1,L]\).
Since \(M\gg\sqrt P\), (2) bounds this sum by \(O(MP^{-1/20})\).
The diagonal costs at most \(O(M)\) for each \(n\).
Consequently the square of the sum on one piece is
\[
 O_\epsilon\big(P^{4\epsilon} M^2(L+L^2P^{-1/20})\big).
\]
Adding the bounds for \(O(N/L)\) pieces gives
\(O_\epsilon(P^{1+2\epsilon-1/40})\) per rectangle.
Taking \(\epsilon=1/200\) proves (1).

### From (1) to a prime

By continuity choose \([b,c]\subset I\), \(0<b<c\), and a small arc
\((\alpha-\eta,\alpha+\eta)\subset(0,1)\) around \(\alpha=y/x\)
so that \(s z\in J\) throughout the product of these intervals.
For a fixed large integer \(H\), consider
\[
 F_H(z)=H^{-1}\left|\sum_{j=0}^{H-1}e(jz)\right|^2 .
\]
This is a finite trigonometric polynomial of constant coefficient 1.
By the geometric sum formula, \(F_H(z)\le1/(H\sin^2(\pi\eta))<1/2\)
when \(z\) has distance at least \(\eta\) from the integers.
The prime number theorem and (1) give
\[
 \sum_{bP<n\le cP}\Lambda(n)F_H(P^2/n-\alpha)=(c-b)P+o(P).
\]
Powers of primes with exponent at least two contribute
\(O_H(\sqrt P(\log P)^2)=o(P)\), by counting each exponent separately.
If no prime in the interval had fractional part \(\{P^2/t\}\) in the
arc, the sum would be at most \((c-b)P/2+o(P)\), a contradiction.
Finally \((P^2\bmod t)/P=(t/P)\{P^2/t\}\), proving the lemma.

## 2. Four primes exclude exact equality

Let \(p\ge100\) be prime and \(X=a(p)\), so \(a(p-1)=X-1\).
The term at \(p(p-1)\) is divisible by \(X(X-1)\), and the larger
term \(a(p^2)\) is divisible by \(X\). Thus \(a(p^2)\ge X^2\).
At equality the interval \([p^2-p,p^2]\) has endpoints of values
\(X(X-1)\) and \(X^2\), so its total increase is \(X\).

Choose one prime from each row below using Section 1 with \(P=p\).
The entries give open intervals. All decimal endpoints are exact.

| Prime | \(t/p\) | \((p^2\bmod t)/p\) |
| --- | --- | --- |
| \(t\) | \((4/3,3/2)\) | \((.10,.125)\) |
| \(q\) | \((3/2,31/20)\) | \((.93,.99)\) |
| \(u\) | \((2.1,2.2)\) | \((.45,.50)\) |
| \(v\) | \((2.1,2.2)\) | \((.06,.09)\) |

For a prime \(s\) in the table set \(i=\lfloor p^2/s\rfloor\) and
\(r=p^2\bmod s\). For \(s=t,u,v\), both \(i(s-1)\) and \(is\) are
inside the final interval. Their offsets below \(p^2\) are \(r+i\)
and \(r\). The offset intervals for \(u,v\) overlap and together
cover \([.10p,.875p]\), which contains the offset interval for \(t\).
Indeed \(p/2.2-1<i<p/2.1\) for \(u,v\).

Write \(Z=a(s-1)\ge X\) and \(a(s)=Z+1\). At the two indices the
terms are \(Zu,(Z+1)v\) for positive integer quotients \(u,v\)
(local letters here). Their positive difference is at most \(X\),
and \(v<X\) since \((Z+1)v\le X^2\). If \(u<v\) the difference
exceeds \(X\), and if \(u>v\) it is negative. Hence the difference
equals \(v=a(is)/a(s)\).

For the prime \(q\), the indices \(iq<(i+1)(q-1)<p^2\) instead
occur in this order since \(r+i>q-1\). Set \(Z=a(q-1)\).
The value \(Zb\) at the second index exceeds the value \((Z+1)d\)
at the first, so \(b\ge d+1\). Their difference is at most \(X\),
giving \(d\ge Z-X\). Thus \(Z\ge 2X\) would force \(Zb>X^2\).
We have \(a(t)\le Z<2X\). The increase across the pair for \(t\) is
therefore greater than \(X(X-1)/(2X-1)\), and by integrality at
least \(X/2\).

For all sufficiently large \(p\) the growth lemma gives
\(a(\lfloor2.1p\rfloor)>4X\). Each of the two covering pairs has
increase less than \(X^2/(4X)=X/4\), contradicting monotonicity.
This proves the first conclusion.

## 3. Bounded multiples and a short final interval

Let \(K\ge1\) be fixed, now allowing \(p\) to be any sufficiently
large positive integer. Suppose
\[
 A=a(p^2)\le KX^2,\qquad A-a(p^2-p)\le KX,\qquad X=a(p).
\]
Use the last two boxes of Section 2 and take \(p\) so large that
\(a(\lfloor2.1p\rfloor)>4KX\). For either covering pair, use
the notation \(Zu,(Z+1)v\) as above. We have \(Z>KX\) and
\(v<X/4\). Once again \(u=v\), since \(u<v\) would give a gap
exceeding \(KX\) and \(u>v\) would give a negative gap.
The terms at integer offsets in \([.10p,.875p]\) therefore lie
in a common interval of value length strictly less than \(X/2\).

Choose \(2K+2\) disjoint open subintervals in \((1.35,1.40)\),
in increasing order. Apply Section 1 to choose primes \(s\)
in that order of \(s/p\), alternating the following conditions,
starting with F.

* F requires \(r/p\in(.83,.85)\) and uses \(j=i+1\).
* R requires \(r/p\in(.10,.125)\) and uses \(j=i\).

Here \(i=\lfloor p^2/s\rfloor\), \(r=p^2\bmod s\).
The offsets of \(is\) and \(j(s-1)\) are in the common central
interval. For F the second offset is \(r-s+1+i\), strictly
between \(.10p\) and \(r\). For R it is \(r+i\), strictly
between \(r\) and \(.875p\).

For each prime put \(Z=a(s-1)\ge X\) and define
\[
 a(is)=(Z+1)v,\qquad a(j(s-1))=Zu,\qquad
 k=u-v,\qquad w=a(is)-a(j(s-1))=v-kZ .
\]
Then \(w<0\) for F and \(w>0\) for R, with \(|w|<X/2\).
Also \(v\le KX^2/(X+1)<KX\), so \(0\le k\le K\).
As \(s\) increases, \(Z\) increases and \(v\) cannot increase.
Indeed, a rise by at least one in \(v\) would raise \(a(is)\)
by at least \(X\), exceeding the central value length.

If \(k\) increased by one or more, \(w\) would decrease by at
least \(X\), which is impossible. At each F to R transition the
strict increase in \(w\) forces a strict decrease in \(k\).
There are \(K+1\) such transitions, contradicting \(0\le k\le K\).

For an odd prime \(p\) with a unit increment at \(p^2\), write
\(A=X((X-1)H+1)\) as in A211384SquareInterval. Since
\(a(p^2-p)\) is divisible by \(X(X-1)\), the final width is
either \(X\) or at least \(X^2\). Thus every sufficiently large
such prime with \(H\le K\) has width at least \(X^2\).
The proof gives no upper bound on \(H\) and does not exclude
that wider case.
