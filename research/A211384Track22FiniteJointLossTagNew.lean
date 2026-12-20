import A211384Track22FiniteJointLossTagCell

/-!
# The new cell is exactly the common part of both multipliers and the raw denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_new_exact (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) (hj : 0<j) :
    cornerNew p q z i j = Nat.gcd (cornerRaw p q z i j)
      (Nat.gcd (multiplier (p*i)) (multiplier (q*j))) := by
  apply Nat.dvd_antisymm (Nat.dvd_gcd (corner_new_raw hp hq hi hj) (corner_charge hp hq hi hj))
  have hp' := Nat.mul_pos hp hi
  have hq' := Nat.mul_pos hq hj
  have ha := positive hp'
  have hb := positive hq'
  have hu := Nat.mul_pos ha hb
  have hv := Nat.mul_pos (positive hz) (modulus_pos (p*q*z))
  have he := Nat.mul_pos (modulus_pos (p*i)) hb
  have hf := Nat.mul_pos ha (modulus_pos (q*j))
  have hm := mul_pos_of_step hp'
  have hn := mul_pos_of_step hq'
  have hr : 0<cornerRaw p q z i j := Nat.pos_of_dvd_of_pos (residual_dvd ..) hu
  have hh : 0<cornerNew p q z i j := Nat.pos_of_dvd_of_pos (residual_dvd ..) hu
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hr).ne' hh.ne').mp
  intro t
  have h₁ := joint_value_mul hm (modulus_pos (p*i)) t
  have h₂ := joint_value_mul hn (modulus_pos (q*j)) t
  rw [multiplier_eq hp'] at h₁
  rw [multiplier_eq hq'] at h₂
  rw [Nat.factorization_gcd hr.ne' (Nat.gcd_pos_of_pos_left _ hm).ne',Finsupp.inf_apply,
    Nat.factorization_gcd hm.ne' hn.ne',Finsupp.inf_apply,cornerNew,cornerRaw,cornerOld,
    joint_value_residual hu hv,joint_value_residual hu (Nat.lcm_pos hv (Nat.lcm_pos he hf)),
    Nat.factorization_lcm hv.ne' (Nat.lcm_pos he hf).ne',Finsupp.sup_apply,
    Nat.factorization_lcm he.ne' hf.ne',Finsupp.sup_apply,
    joint_value_mul ha hb,joint_value_mul (modulus_pos _) hb,joint_value_mul ha (modulus_pos _)]
  omega

theorem joint_origin_exact (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) (hj : 0<j) :
    originJoint p q z d i j = Nat.gcd (residual (cornerRaw p q z i j) d)
      (Nat.gcd (multiplier (p*i)) (multiplier (q*j))) := by
  rw [originJoint,joint_new_exact hp hq hz hi hj]
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
  exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (Nat.dvd_gcd
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) (residual_dvd ..)) (Nat.gcd_dvd_right ..))

end A211384Rounding
#print axioms A211384Rounding.joint_new_exact
#print axioms A211384Rounding.joint_origin_exact
