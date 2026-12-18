import A211384Odd25Base

namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

/-- Removing any divisor of the base gives a strict negative third mixed
difference of log a, with the same relative loss on each such box. -/
theorem First.cube (h : First p q (r*t)) (hr : 1<r) (ht : 0<t) :
    factorG p q (r*t)*(mult r (p*q*t)*mult r t) ≤
      (factorG p q (r*t)-1)*(mult r (p*t)*mult r (q*t)) := by
  have hw := h.ratio_record ht (show t<r*t by simpa using Nat.mul_lt_mul_of_pos_right hr ht)
  rw [mul_left_comm (p*q) r, mul_left_comm p r, mul_left_comm q r,
      mult_eq r (p*q*t), mult_eq r t, mult_eq r (p*t), mult_eq r (q*t)] at hw
  have hpos : 0 < a (p*q*t)*a t*(a (p*t)*a (q*t)) :=
    Nat.mul_pos (Nat.mul_pos (pos _ (Nat.mul_pos (Nat.mul_pos h.hp.pos h.hq.pos) ht))
      (pos _ ht)) (Nat.mul_pos (pos _ (Nat.mul_pos h.hp.pos ht))
      (pos _ (Nat.mul_pos h.hq.pos ht)))
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  convert hw using 1 <;> ring

theorem First.cube_strict (h : First p q (r*t)) (hr : 1<r) (ht : 0<t) :
    mult r (p*q*t)*mult r t < mult r (p*t)*mult r (q*t) := by
  have hc := h.cube hr ht
  have hm := (show 0<r by omega).trans_le
    (mult_lower (Nat.mul_pos h.hp.pos ht) r)
  have hn := (show 0<r by omega).trans_le
    (mult_lower (Nat.mul_pos h.hq.pos ht) r)
  have hg : 0<factorG p q (r*t) := Nat.gcd_pos_of_pos_left _
    (h.hp.pos.trans_le (mult_lower (Nat.mul_pos (by omega : 0<r) ht) p))
  exact Nat.lt_of_mul_lt_mul_left (hc.trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hg (by decide)) (Nat.mul_pos hm hn)))

end A211384Track20
#print axioms A211384Track20.First.cube
#print axioms A211384Track20.First.cube_strict
