import A211384Odd25Side

namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

/-- The entire row below the cofactor left after removing a larger prime
obeys the same proportional deficit. The oddness condition on v is needed
only if p=2. -/
theorem LeastBase.family (h : LeastBase p q (r*(v*t))) (hr : r.Prime)
    (ht : 0<t) (hv : 0<v) (hl : q<r) (ho : ¬2∣p ∨ ¬2∣v) :
    factorG p q (r*(v*t))*mult p (q*t) ≤
      (factorG p q (r*(v*t))-1)*mult p (r*(v*t)) := by
  have hi : p*v*(q*t)<p*q*(r*(v*t)) := by
    rw [show p*v*(q*t)=p*q*(v*t) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (Nat.mul_pos hv ht))
      (Nat.mul_pos h.hp.pos h.hq.pos)
  have hw := mono_product h.prior h.hp.pos
    (h.hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ ht)) hv ho hi
  rw [mul_left_comm v q] at hw
  exact (Nat.mul_le_mul_left _
    (hw.trans (h.side hr (Nat.mul_pos hv ht) hl))).trans h.toFirst.quotient_loss

theorem LeastBase.gap (h : LeastBase p q (r*(v*t))) (hr : r.Prime)
    (ht : 0<t) (hv : 0<v) (hl : q<r) (ho : ¬2∣p ∨ ¬2∣v) :
    factorG p q (r*(v*t))*mult p t ≤
      (factorG p q (r*(v*t))-1)*mult p (r*(v*t)) := by
  have hi : p*q*t<p*q*(r*(v*t)) :=
    Nat.mul_lt_mul_of_pos_left
      ((Nat.le_mul_of_pos_left _ hv).trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (Nat.mul_pos hv ht)))
      (Nat.mul_pos h.hp.pos h.hq.pos)
  have hw := h.toFirst.super_before ht (Nat.lt_of_mul_lt_mul_left hi)
  rw [mul_assoc p q,mult_eq p t,mult_eq p (q*t),mul_right_comm (mult p t)] at hw
  have hx := Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right hw (pos _ ht)) (pos _ (Nat.mul_pos h.hq.pos ht))
  exact (Nat.mul_le_mul_left _ hx).trans (h.family hr ht hv hl ho)

end A211384Track20
#print axioms A211384Track20.LeastBase.family
#print axioms A211384Track20.LeastBase.gap
