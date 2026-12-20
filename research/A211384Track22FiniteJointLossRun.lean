import A211384Track22FiniteJointLossLevels

/-!
# The whole requirement divides the earlier multiplier lcm raised to the number of available levels
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointLevels (p z : Nat) := jointLength z-z.factorization p

theorem joint_chain_charge (hp : IsPrime p) (hi : CornerIndex z i)
    (hd : a z∣d) (hb : ∀ j, CornerIndex z j → ¬a (p*j)∣a z → originPiece p d j∣b)
    (hn : jointLength i<z.factorization p+n) :
    a (p*i)∣b^n*d := by
  induction n generalizing i with
  | zero =>
    have he : a (p*i)∣a z := by
      by_contra h
      have := joint_length_full hp hi (hi.exact hp h).1
      omega
    exact Nat.dvd_trans (Nat.dvd_trans he hd) (Nat.dvd_mul_left ..)
  | succ n ih =>
    by_cases he : a (p*i)∣a z
    · exact Nat.dvd_trans (Nat.dvd_trans he hd) (Nat.dvd_mul_left ..)
    have hv := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1
    rw [←multiplier_eq hv,Nat.pow_succ']
    apply corner_strip_discount (mul_pos_of_step hv) (modulus_pos _)
    · refine tie_fund_mod hp hi.1 (Nat.dvd_trans (Nat.dvd_trans (divides hi.2.2) hd)
        (Nat.dvd_mul_left ..)) ?_
      intro j hj hl hu
      have := joint_length_drops hj hl hu
      exact ih (hi.down hj hl hu) (by omega)
    rw [multiplier_eq hv]
    exact hb i hi he

theorem joint_chain_cost (hp : IsPrime p) (hz : 0<z) (hd : a z∣d)
    (ha : a (p*z)=modulus (p*z))
    (hb : ∀ j, CornerIndex z j → ¬a (p*j)∣a z → originPiece p d j∣b) :
    residual (a (p*z)) d∣b^jointLevels p z := by
  rw [residual_spec (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hz)),ha]
  refine tie_fund_mod hp hz (Nat.dvd_trans hd (Nat.dvd_mul_left ..)) ?_
  intro i hi hl hu
  apply joint_chain_charge hp ⟨hi,hl,hu⟩ hd hb
  have := joint_length_drops hi hl hu
  unfold jointLevels
  omega

theorem joint_chain_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) :
    requirement p q z∣jointStepLcm p z^jointLevels p z := by
  have he : requirement p q z=residual (a (p*z)) (K p (q*z)*a z) := by
    rw [←quot p z,residual_scale (q_pos (Nat.zero_lt_of_lt hp.large) hz) (positive hz),
      ←tie_share_pitch hp.large hq.large hz,tie_share_formula hp.large hq.large hz,
      Nat.mul_comm (modulus ..)]
    rfl
  rw [he]
  exact joint_chain_cost hp hz (Nat.dvd_mul_left ..) ha
    (fun _ hi hn=>Nat.dvd_trans (Nat.gcd_dvd_right ..) (joint_essential_step hp hi hn))

end A211384Rounding
#print axioms A211384Rounding.joint_chain_charge
#print axioms A211384Rounding.joint_chain_cost
#print axioms A211384Rounding.joint_chain_cover
