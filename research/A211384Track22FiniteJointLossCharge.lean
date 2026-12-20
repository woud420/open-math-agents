import A211384Track22FiniteJointLossStart

/-!
# Repeated minima force the corresponding prime power in their greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Nat}

theorem JointFirst.charge (h : JointFirst p z (jointFoot p q z) t (k+1) i)
    (h' : JointFirst p z (jointFoot p q z) t (k+l+1) i)
    (hp : IsPrime p) (ht : IsPrime t) :
    t^(l+1)∣multiplier (p*i) ∧ ¬p∣z/i := by
  let d := jointFoot p q z
  let x := residual (a (p*i)) d
  have hi := h.1
  have h₀ := positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1)
  have hx := Nat.pos_of_dvd_of_pos (residual_dvd _ d) h₀
  have hv := ((prime_iff.mp ht).pow_dvd_iff_le_factorization hx.ne').mp h'.2.1
  have hy := Nat.zero_lt_of_lt hi.2.1
  obtain ⟨b,hb,hb',hw⟩ := joint_value_cut hx ht k
  have hd : modulus (p*i)∣b*d := by
    refine tie_fund_mod hp hi.1 (Nat.dvd_trans (divides hi.2.2)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _)) ?_
    intro j hj hl hd
    have h₁ := positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hj)
    have h₂ := Nat.pos_of_dvd_of_pos (residual_dvd _ d) h₁
    apply (residual_spec h₁).mp
    apply hw _ h₂ (corner_strip_pair h₀ h₁ (divides (Nat.mul_dvd_mul_left _ hd)))
    have hh : ¬t^(k+1)∣residual (a (p*j)) d := h.2.2 j hj hl hd
    rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization h₂.ne'] at hh
    omega
  have hl : x∣multiplier (p*i)*b := by
    rw [residual_spec h₀,←multiplier_eq (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1),
      Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ hd
  constructor
  · have hm := mul_pos_of_step (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1)
    have h₁ := joint_value_dvd hx (Nat.mul_pos hm hb) hl t
    rw [joint_value_mul hm hb] at h₁
    exact ((prime_iff.mp ht).pow_dvd_iff_le_factorization hm.ne').mpr (by omega)
  apply (hi.exact hp _).1
  intro hd'
  have h₁ := (residual_spec h₀).mpr (show a (p*i)∣1*d from
    Nat.dvd_trans hd' (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _))
  have h₂ := Nat.eq_one_of_dvd_one (Nat.dvd_trans h.2.1 h₁)
  exact (Nat.one_lt_pow (Nat.succ_ne_zero _) ht.large).ne' h₂

end A211384Rounding
#print axioms A211384Rounding.JointFirst.charge
