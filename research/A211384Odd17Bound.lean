import A211384Odd17Row
import A211384MidOddLast

/-!
# A uniform exponential saving at every odd pair beyond three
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
theorem large_1945 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp₀ : 5≤p) (hqr : q≤r) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    2^1945*common p q r < cost p q r := by
  obtain ⟨h₀,h₁,h₂⟩ := raise hp hq hr ho hp₀ hqr he hv
  by_cases hh : 101≤p
  · have hc := odd_cost_1443 hp hq hr hh (by omega) (by omega) he hv
    have h₃ : 2692000<p*q := extended_size hp hq hr hc (w:=1500)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by omega)
    have h₄ : 1641≤q := by
      by_contra! hl
      have := Nat.mul_le_mul (show p≤1640 by omega) (show q≤1640 by omega)
      omega
    have hn := Nat.mul_le_mul h₃.le (h₄.trans hqr)
    have hc' := odd_cost_1783 hp hq hr hh h₄ (by omega) he hv
    have h₅ : 3840000<p*q := extended_size hp hq hr hc' (w:=1641)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) h₄
    have h₆ : 1950≤q := threshold ho h₅ (by decide)
    have := Nat.mul_le_mul h₅.le (h₆.trans hqr)
    exact big_357 hp hq hr hh h₆ (by omega) he hv
  have hq₀ : 19040≤q := by
    have := Nat.mul_le_mul_right q (show p≤100 by omega)
    omega
  have hn := Nat.mul_le_mul h₀.le (hq₀.trans hqr)
  exact small_357 hp hq hr hp₀ hq₀ (by omega) he hv

theorem size_1945 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hqr : q≤r) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    4594500<p*q ∧ 2143≤q ∧ 9840000000<p*q*r := by
  obtain ⟨_,h₁,_⟩ := three_primes hp hq hr ho hqr he hv
  have hl : 4594500<p*q := by
    by_cases hh : 5≤p
    · exact extended_size hp hq hr (large_1945 hp hq hr ho hh hqr he hv) (w:=1379)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by omega)
    have hh' : p=2 ∨ p=3 := by have := hp.two_le;have := hp.eq_two_or_odd;omega
    rcases hh' with rfl|rfl
    · have := even_above_table hq hr hqr ho he hv
      omega
    have := triple_cutoff hq hr hqr ho he hv
    omega
  have hq' : 2143≤q := threshold ho hl (by decide)
  exact ⟨hl,hq',(by decide : 9840000000<4594501*2143).trans_le
    (Nat.mul_le_mul hl (hq'.trans hqr))⟩

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.large_1945
#print axioms A211384Short.Odd17.size_1945
