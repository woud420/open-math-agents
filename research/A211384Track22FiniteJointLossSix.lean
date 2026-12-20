import A211384Track22FiniteJointLossNumerators

/-!
# Outside five earlier denominators the remaining part divides six normalized numerators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointSix (p q r s w : Nat) := Nat.gcd (jointGains p q r s w) (jointGains q p s r w)

theorem joint_six_pos (hp : 0<p) (hs : 0<s) (hw : 0<w) : 0<jointSix p q r s w :=
  Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (rise_num_pos hp hs hw))

theorem joint_five_pos (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (hw : 0<w) :
    0<jointFive p q r s w :=
  Nat.lcm_pos (loss_pos hp hw) (Nat.lcm_pos
    (Nat.lcm_pos (loss_pos hp (Nat.mul_pos hs hw)) (loss_pos hp (Nat.mul_pos hr hw)))
    (Nat.lcm_pos (loss_pos hp (Nat.mul_pos hq hw)) (loss_pos hq (Nat.mul_pos hp hw))))

theorem joint_five_symm (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (hw : 0<w) :
    jointFive p q r s w=jointFive q p s r w := by
  rw [jointFive,jointFive,rise_symmetric hp hq hw,
    rise_symmetric hp hq (Nat.mul_pos hs hw),rise_symmetric hp hq (Nat.mul_pos hr hw),
    Nat.lcm_comm (lossDiv q p (s*w)),Nat.lcm_comm (lossDiv p r (q*w))]

theorem joint_gain_half (hp : 0<p) (hq : 0<q) (hr : 1<r) (hs : 1<s) (hw : 0<w) :
    residual (cornerRaw p q (r*(s*w)) (s*w) (r*w)) (jointFive p q r s w^2)∣
      jointGains p q r s w := by
  apply joint_gain_route hp hq hr hs hw (Nat.dvd_lcm_left ..)
  · exact Nat.dvd_trans (Nat.dvd_lcm_left ..) (Nat.dvd_trans
      (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..))
  · exact Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_trans
      (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..))
  exact Nat.dvd_trans (Nat.dvd_lcm_left ..) (Nat.dvd_trans
    (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_right ..))

theorem joint_gain_six (hp : 0<p) (hq : 0<q) (hr : 1<r) (hs : 1<s) (hw : 0<w) :
    cornerRaw p q (r*(s*w)) (s*w) (r*w)∣jointSix p q r s w*jointFive p q r s w^2 := by
  have hr' := Nat.zero_lt_of_lt hr
  have hs' := Nat.zero_lt_of_lt hs
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd (a (p*(s*w))*a (q*(r*w)))
    (a (r*(s*w))*modulus (p*q*(r*(s*w)))))
    (Nat.mul_pos (positive (Nat.mul_pos hp (Nat.mul_pos hs' hw)))
      (positive (Nat.mul_pos hq (Nat.mul_pos hr' hw))))
  apply (residual_spec hv).mp
  apply Nat.dvd_gcd (joint_gain_half hp hq hr hs hw)
  rw [corner_link_swap,Nat.mul_left_comm r s,joint_five_symm hp hq hr' hs' hw]
  exact joint_gain_half hq hp hs hr hw

end A211384Rounding
#print axioms A211384Rounding.joint_six_pos
#print axioms A211384Rounding.joint_five_pos
#print axioms A211384Rounding.joint_five_symm
#print axioms A211384Rounding.joint_gain_half
#print axioms A211384Rounding.joint_gain_six
