import A211384Odd25Choice

namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

theorem First.quotient_loss (h : First p q z) :
    factorG p q z*mult p (q*z) ≤ (factorG p q z-1)*mult p z := by
  have hw := h.upper
  rw [mul_assoc p q, mult_eq p (q*z), mult_eq p z,
    mul_right_comm (mult p (q*z)),←mul_assoc (factorG ..),
    ←mul_assoc (factorG ..),←mul_assoc (factorG .. - 1)] at hw
  have hz : 0<z := by have := h.hz;omega
  have hh := Nat.le_of_mul_le_mul_right hw (pos _ (Nat.mul_pos h.hq.pos hz))
  rw [←mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_right hh (pos _ hz)

theorem LeastBase.side (h : LeastBase p q (r*t)) (hr : r.Prime) (ht : 0<t)
    (hl : q<r) : mult p (q*t) ≤ mult p (q*(r*t)) := by
  by_contra! hc
  rw [mul_left_comm q r] at hc
  have := h.hq.two_le
  have hd : First p r (q*t) := ⟨h.hp,hr,by omega,
    h.hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ ht),hc,
    by rw [show p*r*(q*t)=p*q*(r*t) by ring]; exact h.prior⟩
  exact (Nat.mul_lt_mul_of_pos_right hl ht).not_ge (h.least hd (by ring))

end A211384Track20
#print axioms A211384Track20.First.quotient_loss
#print axioms A211384Track20.LeastBase.side
