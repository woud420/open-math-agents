import A211384Track20Recover

namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

theorem First.super_before (h : First p q z) (ht : 0<t) (hl : t<z) :
    a (p*t)*a (q*t) ≤ a (p*q*t)*a t := by
  have hi := Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos h.hp.pos h.hq.pos)
  by_cases hb : 1<t
  · exact super h.prior h.hp.pos h.hq.pos hb h.odd hi
  rw [show t=1 by omega, mul_one] at hi
  rw [show t=1 by omega, mul_one, mul_one, mul_one, show a 1=1 by decide, mul_one]
  exact prime_product h.prior h.hp h.hq h.odd hi

theorem First.upper (h : First p q z) :
    factorG p q z*(a (p*q*z)*a z) ≤
      (factorG p q z-1)*(a (p*z)*a (q*z)) := by
  have hw := Nat.mul_le_mul_right (a z) h.weighted
  rw [Nat.sub_mul, one_mul, mult_eq p z, mult_eq q z,
    show mult p z*a z*(mult q z*a z)=mult p z*mult q z*a z*a z by ring,
    ←mul_assoc (factorG ..), ←mul_assoc (factorG ..)]
  rw [add_mul] at hw
  omega

/-- The mixed quotient at the least decrease is quantitatively below every
earlier mixed quotient, including the one at the unit base. -/
theorem First.ratio_record (h : First p q z) (ht : 0<t) (hl : t<z) :
    factorG p q z*(a (p*q*z)*a z)*(a (p*t)*a (q*t)) ≤
      (factorG p q z-1)*(a (p*z)*a (q*z))*(a (p*q*t)*a t) :=
  Nat.mul_le_mul h.upper (h.super_before ht hl)

end A211384Track20
#print axioms A211384Track20.First.super_before
#print axioms A211384Track20.First.upper
#print axioms A211384Track20.First.ratio_record
