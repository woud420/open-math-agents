import A211384Odd17Cost

/-!
# Tripling on a larger band of bases using the verified reader
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Odd17
open A211384GrowthTriple A211384Short.Triple
variable {p q r n m x y z t k u v d N G C B : ℕ}

set_option exponentiation.threshold 1600
theorem ticket (hx : 0<x) (hl : x≤t) (hu : t≤y) (hh : 3*x≤5000000)
    (hy : y≤2500000) (ht : 2^B*table5 y < readTerm (3*x)) : 2^B < mult 3 t := by
  rw [readTerm_eq (by omega) hh (by omega),table_eq y (by omega) hy] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a t)
  rw [←mult_eq]
  exact (Nat.mul_le_mul_left _ (increasing.monotone hu)).trans_lt
    (ht.trans_le (increasing.monotone (Nat.mul_le_mul_left _ hl)))

theorem further (h : 800000≤t) (ht : t≤1600000) : 2^568 < mult 3 t := by
  by_cases h₁ : t≤900000
  · exact ticket (by decide) h h₁ (by decide) (by decide) (by decide +kernel)
  by_cases h₂ : t≤1000000
  · exact ticket (by decide : 0<900000) (by omega) h₂ (by decide) (by decide) (by decide +kernel)
  by_cases h₃ : t≤1150000
  · exact ticket (by decide : 0<1000000) (by omega) h₃ (by decide) (by decide) (by decide +kernel)
  by_cases h₄ : t≤1400000
  · exact ticket (by decide : 0<1150000) (by omega) h₄ (by decide) (by decide) (by decide +kernel)
  exact ticket (by decide : 0<1400000) (by omega) ht (by decide) (by decide) (by decide +kernel)

theorem advance (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hp₀ : 5≤p) (hqr : q≤r) (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2) :
    105000 < p*q := by
  have ht := first_size hp hq hr ho hp₀ he hv
  have h₁ : 230≤q := by
    by_contra! hh
    have := Nat.mul_le_mul ho.le hh.le
    have := Nat.mul_le_mul (show p≤230 by omega) hh.le
    omega
  have hn := Nat.mul_le_mul ht.le (h₁.trans hqr)
  have hc : 2^283*common p q r < cost p q r := by
    apply odd_cost hp hq hr ho hp₀ he hv
    intro u v hu hw hl
    exact rounded he hw hl (by decide : 400≤800000) (by omega) (fun _ => further)
  exact product_size hp hq hr hc (by decide) (by decide) (by decide +kernel) (by omega)

end Odd17

end A211384Short
#print axioms A211384Short.Odd17.further
#print axioms A211384Short.Odd17.advance
