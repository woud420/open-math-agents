import A211384Odd25Family

namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

/-- The gain on moving from t to p*t in the r-row dominates the analogous
gain in the q-row by the full gcd factor, with no coprimality assumptions. -/
theorem LeastBase.relative_gain (h : LeastBase p q (r*t)) (hr : r.Prime) (ht : 0<t)
    (hl : q<r) :
    factorG p q (r*t)*(mult r t*mult q (p*t)) ≤
      (factorG p q (r*t)-1)*(mult r (p*t)*mult q t) := by
  have hw := (Nat.mul_le_mul_left _ (h.side hr ht hl)).trans h.toFirst.quotient_loss
  have comm (u : ℕ) : mult p (u*t)*mult u t = mult u (p*t)*mult p t := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
    rw [mul_assoc,←mult_eq,←mult_eq,mul_assoc,←mult_eq,←mult_eq,mul_left_comm p u]
  have hu := Nat.mul_le_mul_right (mult q t*mult r t) hw
  rw [←mul_assoc, mul_assoc (factorG ..) _ (mult q t),comm,
    mul_comm (mult q t) (mult r t), ←mul_assoc _ (mult r t) (mult q t), mul_assoc (factorG .. - 1) _ (mult r t), comm] at hu
  refine Nat.le_of_mul_le_mul_right ?_ (h.hp.pos.trans_le (mult_lower ht p))
  convert hu using 1 <;> ring

end A211384Track20
#print axioms A211384Track20.LeastBase.relative_gain
