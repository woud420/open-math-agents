import A211384Odd17ShortPrices
import A211384MidCompactCutoff
import A211384MidTripleCutoff

/-!
# A single lower bound for all products of three primes with distinct first two factors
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

theorem odd_first (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp₀ : 5≤p) (hqr : q≤r) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    1904000<p*q ∧ 2^1260*common p q r < cost p q r := by
  by_cases hh : 101≤p
  · exact large_first hp hq hr ho hh hqr he hv
  have hp' : p≤100 := by omega
  have h0 := advance hp hq hr ho hp₀ hqr he hv
  have hq0 : 1050≤q := by have := Nat.mul_le_mul_right q hp';omega
  have hn0 : 110000000≤p*q*r := (by decide : 110000000≤105000*1050).trans
    (Nat.mul_le_mul h0.le (hq0.trans hqr))
  have hc0 := small_3 hp hq hr hp₀ hq0 hn0 he hv
  have h1 : 260000<p*q := product_size hp hq hr hc0 (by decide) (by decide) (by decide +kernel) (by omega)
  have hq1 : 2600≤q := by have := Nat.mul_le_mul_right q hp';omega
  have hn1 : 676000000≤p*q*r := (by decide : 676000000≤260000*2600).trans
    (Nat.mul_le_mul h1.le (hq1.trans hqr))
  have hc1 := small_9 hp hq hr hp₀ hq1 hn1 he hv
  have h2 : 720000<p*q := product_size hp hq hr hc1 (by decide) (by decide) (by decide +kernel) (by omega)
  have hq2 : 7200≤q := by have := Nat.mul_le_mul_right q hp';omega
  have hn2 : 5184000000≤p*q*r := (by decide : 5184000000≤720000*7200).trans
    (Nat.mul_le_mul h2.le (hq2.trans hqr))
  have hc2 := small_33 hp hq hr hp₀ hq2 hn2 he hv
  have h3 : 1140000<p*q := product_size hp hq hr hc2 (by decide) (by decide) (by decide +kernel) (by omega)
  have hq3 : 11400≤q := by have := Nat.mul_le_mul_right q hp';omega
  have hn3 : 12996000000≤p*q*r := (by decide : 12996000000≤1140000*11400).trans
    (Nat.mul_le_mul h3.le (hq3.trans hqr))
  have hc3 := small_91 hp hq hr hp₀ hq3 hn3 he hv
  have h4 : 1875000<p*q := product_size hp hq hr hc3 (by decide) (by decide) (by decide +kernel) (by omega)
  have hq4 : 18750≤q := by have := Nat.mul_le_mul_right q hp';omega
  have hn4 : 35156250000≤p*q*r := (by decide : 35156250000≤1875000*18750).trans
    (Nat.mul_le_mul h4.le (hq4.trans hqr))
  have hc4 := small_117 hp hq hr hp₀ hq4 hn4 he hv
  have h5 : 1904000<p*q := product_size hp hq hr hc4 (by decide) (by decide) (by decide +kernel) (by omega)
  exact ⟨h5,hc4⟩

theorem three_primes (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hqr : q≤r) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    1904000<p*q ∧ 1379<q ∧ 2627520000<p*q*r := by
  have hl : 1904000<p*q := by
    by_cases hh : 5≤p
    · exact (odd_first hp hq hr ho hh hqr he hv).1
    have hh' : p=2 ∨ p=3 := by have := hp.two_le;have := hp.eq_two_or_odd;omega
    rcases hh' with rfl|rfl
    · have := even_above_table hq hr hqr ho he hv
      omega
    have := triple_cutoff hq hr hqr ho he hv
    omega
  have h₁ : 1380≤q := by
    by_contra! ha
    have := Nat.mul_le_mul (show p≤1379 by omega) (show q≤1379 by omega)
    omega
  exact ⟨hl,by omega,(by decide : 2627520000<1904001*1380).trans_le
    (Nat.mul_le_mul hl (h₁.trans hqr))⟩

theorem below (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hqr : q≤r) (hv : mult 2 (p*q*r)=2)
    (hs : p*q≤1904000 ∨ q≤1379 ∨ p*q*r≤2627520000) : Decrease (2*(p*q*r)) := by
  by_contra he
  have := three_primes hp hq hr ho hqr he hv
  omega

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.odd_first
#print axioms A211384Short.Odd17.three_primes
#print axioms A211384Short.Odd17.below
