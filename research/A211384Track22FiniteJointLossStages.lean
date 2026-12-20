import A211384Track22FiniteJointLossRun

/-!
# A deterministic cap involving both earlier multiplier families and the top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_gcd_power (hx : 0<x) (hy : 0<y) (hu : u∣x^n) (hv : u∣y^n) :
    u∣(Nat.gcd x y)^n := by
  have hh := Nat.pos_of_dvd_of_pos hu (Nat.pow_pos hx)
  apply (Nat.factorization_le_iff_dvd hh.ne' (Nat.pow_pos
    (Nat.gcd_pos_of_pos_left y hx)).ne').mp
  intro t
  rw [joint_value_pow,Nat.factorization_gcd hx.ne' hy.ne',Finsupp.inf_apply]
  have h₁ := joint_value_dvd hh (Nat.pow_pos hx) hu t
  have h₂ := joint_value_dvd hh (Nat.pow_pos hy) hv t
  rw [joint_value_pow] at h₁ h₂
  rcases le_total (x.factorization t) (y.factorization t) with h|h
  · rwa [inf_eq_left.mpr h]
  rwa [inf_eq_right.mpr h]

theorem joint_top_charge (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    requirement p q z∣(Nat.gcd (requirement p q z)
      (Nat.lcm (multiplier (p*q*z)) (lossDiv p q z)))^2 := by
  let l := Nat.lcm (multiplier (p*q*z)) (lossDiv p q z)
  have hr := requirement_pos hp hq hz
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp hq) hz)
  have hd : 0<lossDiv p q z := by
    rw [need_greedy hp hq hz]
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) hr
  apply joint_gcd_power hr (Nat.lcm_pos hm hd) (dvd_pow_self _ (by decide))
  rw [Nat.pow_two]
  exact Nat.dvd_trans (show requirement p q z∣lossDiv p q z*multiplier (p*q*z) by
    rw [need_greedy hp hq hz]
    exact (residual_spec hr).mp (Nat.dvd_refl _))
      (Nat.mul_dvd_mul (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_left ..))

def jointStages (p q z : Nat) := max 2 (max (jointLevels p z) (jointLevels q z))

theorem joint_steps_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z∣jointStepShare p q z^jointStages p q z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  apply joint_gcd_power (joint_both_pos hp') (Nat.gcd_pos_of_pos_left _
    (requirement_pos hp' hq' hz))
  · apply joint_gcd_power (joint_step_pos hp') (joint_step_pos hq')
    · exact Nat.dvd_trans (joint_chain_cover hp hq hz ha)
        (Nat.pow_dvd_pow _ (by unfold jointStages;omega))
    rw [need_symm]
    exact Nat.dvd_trans (joint_chain_cover hq hp hz hb)
      (Nat.pow_dvd_pow _ (by unfold jointStages;omega))
  exact Nat.dvd_trans (joint_top_charge hp' hq' hz) (Nat.pow_dvd_pow _ (le_max_left ..))

theorem joint_stages_le (hz : 1<z) : jointStages p q z≤jointLength z+1 := by
  have := joint_length_pos hz
  unfold jointStages jointLevels
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_gcd_power
#print axioms A211384Rounding.joint_top_charge
#print axioms A211384Rounding.joint_steps_cover
#print axioms A211384Rounding.joint_stages_le
