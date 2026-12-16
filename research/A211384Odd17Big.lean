import A211384Odd17Prices
import A211384MidOddCosts

/-!
# Five successive lower bounds on the product at large first primes
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Odd17
open A211384GrowthTriple A211384Short.Triple
variable {p q r n m x y z t k u v d N G C B : ℕ}

open A211384Short.Mid
set_option exponentiation.threshold 5000
theorem threshold (ho : p<q) (h : t<p*q) (hk : k*k≤t) : k≤q := by
  by_contra! hh
  exact (hk.trans_lt h).not_ge (Nat.mul_le_mul (ho.trans hh).le hh.le)

theorem large_first (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp₀ : 101≤p) (hqr : q≤r) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    1904000<p*q ∧ 2^1260*common p q r < cost p q r := by
  have h0 := advance hp hq hr ho (by omega) hqr he hv
  have hq0 : 320≤q := threshold ho h0 (by decide)
  have hn0 : 33600000≤p*q*r := (by decide : 33600000≤105000*320).trans
    (Nat.mul_le_mul h0.le (hq0.trans hqr))
  have hc0 := price_3 hp hq hr hp₀ hq0 hn0 he hv
  have h1 : 260000<p*q := product_size hp hq hr hc0 (by decide) (by decide) (by decide +kernel) (by omega)
  have hq1 : 500≤q := threshold ho h1 (by decide)
  have hn1 : 125000000≤p*q*r := (by decide : 125000000≤260000*500).trans
    (Nat.mul_le_mul h1.le (hq1.trans hqr))
  have hc1 := price_5 hp hq hr hp₀ hq1 hn1 he hv
  have h2 : 720000<p*q := product_size hp hq hr hc1 (by decide) (by decide) (by decide +kernel) (by omega)
  have hq2 : 800≤q := threshold ho h2 (by decide)
  have hn2 : 500000000≤p*q*r := (by decide : 500000000≤720000*800).trans
    (Nat.mul_le_mul h2.le (hq2.trans hqr))
  have hc2 := odd_cost_964 hp hq hr hp₀ hq2 hn2 he hv
  have h3 : 1140000<p*q := product_size hp hq hr hc2 (by decide) (by decide) (by decide +kernel) (by omega)
  have hq3 : 1000≤q := threshold ho h3 (by decide)
  have hn3 : 1000000000≤p*q*r := (by decide : 1000000000≤1140000*1000).trans
    (Nat.mul_le_mul h3.le (hq3.trans hqr))
  have hc3 := odd_cost_1198 hp hq hr hp₀ hq3 hn3 he hv
  have h4 : 1875000<p*q := product_size hp hq hr hc3 (by decide) (by decide) (by decide +kernel) (by omega)
  have hq4 : 1200≤q := threshold ho h4 (by decide)
  have hn4 : 1700000000≤p*q*r := (by decide : 1700000000≤1875000*1200).trans
    (Nat.mul_le_mul h4.le (hq4.trans hqr))
  have hc4 := odd_cost_1260 hp hq hr hp₀ hq4 hn4 he hv
  have h5 : 1904000<p*q := product_size hp hq hr hc4 (by decide) (by decide) (by decide +kernel) (by omega)
  exact ⟨h5,hc4⟩

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.large_first
