import A211384Track22FiniteCofaceMirrorToll
import A211384Track22FiniteJointLossNumerators

/-!
# Replacing the common upper quotient by the normalized mixed increases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def mirrorExchange (p r x : Nat) :=
  riseNum p r (p*x)*lossDiv p r x

theorem mirror_rise_exchange (hp : 0<p) (hr : 0<r) (hx : 0<x) :
    riseNum p p (r*x)∣riseNum p p x*mirrorExchange p r x := by
  have hu := q_pos hp (Nat.mul_pos hp (Nat.mul_pos hr hx))
  have hv := q_pos hp (Nat.mul_pos hp hx)
  have hw := q_pos hp hx
  have ht := joint_route_three (z:=Q p (r*x)) hu hv hw
  rw [Nat.mul_left_comm p r x,Nat.mul_comm (residual ..),Nat.mul_assoc] at ht
  rw [riseNum,Nat.mul_left_comm p r x]
  exact ht

theorem mirror_common_exchange (hp : 0<p) (hr : 0<r) (hs : 0<s) (hx : 0<x) :
    Nat.gcd (riseNum p p (r*x)) (riseNum p p (s*x))∣
      riseNum p p x*Nat.gcd (mirrorExchange p r x) (mirrorExchange p s x) := by
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) (mirror_rise_exchange hp hr hx))
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) (mirror_rise_exchange hp hs hx))

end A211384Rounding
#print axioms A211384Rounding.mirror_rise_exchange
#print axioms A211384Rounding.mirror_common_exchange
