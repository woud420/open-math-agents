import A211384TripleHighBand

/-!
# The quadratic test in terms of independent common factors
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple
variable {p q r : ℕ}

theorem exact_descent (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hl : cost p q r * cost p r q * excess p q r ≤ p^2) : Earlier (2*(p*q*r)) := by
  have hn := eight hp hq hr
  rw [←exact_product hp hq hr hv hw 0] at hl
  rw [mul_assoc p q r] at hn hv hw ⊢
  exact lower_descent hp hn hv hw hl

theorem row_high (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q) (ho' : p<r)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) (i : ℕ) :
    2^82 * (common p q r * common p r q) * excess p q r < lowerTerms p (q*r) i := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hw := double_floor (small he) (show 500≤p*q*r-1 by omega) (by omega)
  rw [exact_product hp hq hr hv (by omega)]
  have h₁ := uniform_cost hp hq hr ho hv he
  rw [mul_right_comm p q r] at hv he
  have h₂ := uniform_cost hp hr hq ho' hv he
  have hx : 0<excess p q r := missing_pos _ (Nat.gcd_pos_of_pos_left _
    (pos _ (Nat.mul_pos hp.pos hq.pos)))
  apply Nat.mul_lt_mul_of_pos_right _ hx
  rw [show (2:ℕ)^82=2^41*2^41 by decide,mul_mul_mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_lt h₁ h₂

end Triple

end A211384Short
#print axioms A211384Short.Triple.exact_descent
#print axioms A211384Short.Triple.row_high
