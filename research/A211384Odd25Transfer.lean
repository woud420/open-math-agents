import A211384Odd25Cube

namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

/-- Replacing q by a prime divisor r of the base gives another least decrease
unless multiplication by p raises the r-row by at least the prescribed ratio. -/
theorem First.transfer (h : First p q (r*t)) (hr : r.Prime) (ht : 0<t)
    (ho : p≠2 ∨ r≠2) :
    First p r (q*t) ∨
    factorG p q (r*t)*mult r t ≤ (factorG p q (r*t)-1)*mult r (p*t) := by
  by_cases hd : mult r (p*(q*t)) < mult r (q*t)
  · left
    have hh : First r p (q*t) := ⟨hr,h.hp,ho.symm,h.hq.one_lt.trans_le
      (Nat.le_mul_of_pos_right _ ht),hd,
      by rw [show r*p*(q*t)=p*q*(r*t) by ring]; exact h.prior⟩
    exact hh.swap
  right
  rw [←mul_assoc p q] at hd
  have hc := h.cube hr.one_lt ht
  have hm := Nat.mul_le_mul_left (factorG p q (r*t))
    (Nat.mul_le_mul_right (mult r t) (le_of_not_gt hd))
  rw [mul_comm (mult r (q*t)),←mul_assoc] at hm
  rw [←mul_assoc (factorG p q (r*t)-1)] at hc
  exact Nat.le_of_mul_le_mul_right (hm.trans hc)
    (hr.pos.trans_le (mult_lower (Nat.mul_pos h.hq.pos ht) r))

theorem First.transfer_strict (h : First p q (r*t)) (hr : r.Prime) (ht : 0<t)
    (ho : p≠2 ∨ r≠2) :
    First p r (q*t) ∨ mult r t < mult r (p*t) := by
  refine (h.transfer hr ht ho).imp_right fun hc => ?_
  have hg : 0<factorG p q (r*t) := Nat.gcd_pos_of_pos_left _
    (h.hp.pos.trans_le (mult_lower (Nat.mul_pos hr.pos ht) p))
  exact Nat.lt_of_mul_lt_mul_left (hc.trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hg (by decide))
      (hr.pos.trans_le (mult_lower (Nat.mul_pos h.hp.pos ht) r))))

end A211384Track20
#print axioms A211384Track20.First.transfer
#print axioms A211384Track20.First.transfer_strict
