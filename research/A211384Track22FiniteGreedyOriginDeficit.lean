import A211384Track22FiniteGreedyOriginPlate

/-!
# The number of unused multiples bounds cancellation at the final greedy step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originSlack (p q z : Nat) :=
  requirement p q z-multiplier (p*q*z)*cornerNum p q z

theorem Peak.origin_slack (h : Peak p q z) :
    0<originSlack p q z ∧ originSlack p q z≤
      (slots p q z+1-multiplier (p*q*z))*cornerNum p q z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hb := corner_num_slots hp hq (Nat.zero_lt_of_lt h.base)
  have hd := h.corner_num_lower
  rw [originSlack,Nat.sub_mul]
  omega

theorem origin_deficit_dvd (hu : 0<u) : residual u (x*u-y*m)∣residual u m := by
  rw [residual_spec hu]
  have hv : Nat.gcd u m∣x*u-y*m :=
    Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left ..) _)
      (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right ..) _)
  exact Nat.dvd_trans (dvd_of_eq (residual_mul u m).symm) (Nat.mul_dvd_mul_left _ hv)

theorem origin_slack_dvd (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    residual (requirement p q z) (originSlack p q z)∣lossDiv p q z := by
  rw [need_greedy hp hq hz,originSlack,Nat.mul_comm (multiplier _)]
  simpa only [Nat.one_mul] using origin_deficit_dvd (requirement_pos hp hq hz)
    (x:=1) (y:=cornerNum p q z) (m:=multiplier (p*q*z))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_slack
#print axioms A211384Rounding.origin_deficit_dvd
#print axioms A211384Rounding.origin_slack_dvd
