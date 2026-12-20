import A211384Track22FiniteJointLossDilation

/-!
# A large product in actual multipliers sharing the same strict denominator or top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointStepShare (p q z : Nat) :=
  Nat.gcd (jointBoth p q z) (Nat.gcd (requirement p q z)
    (Nat.lcm (multiplier (p*q*z)) (lossDiv p q z)))

def jointStepPart (p q z : Nat) :=
  Nat.gcd (jointStepLcm p z) (Nat.gcd (requirement p q z)
    (Nat.lcm (multiplier (p*q*z)) (lossDiv p q z)))

theorem JointExact.top (h : JointExact p q z k b c u t n) :
    ∃ a₀,t^a₀∣(Nat.gcd (requirement p q z)
      (Nat.lcm (multiplier (p*q*z)) (lossDiv p q z))) ∧ n≤8*a₀ := by
  obtain ⟨i,j,_,hn,_,_,_,_,_,hd,he,_,_,_,_,ht,_,_,hh⟩ := h
  refine ⟨(jointSaved z k b t n-1)/4+1,Nat.dvd_gcd ?_ ?_,he⟩
  · exact Nat.dvd_trans (Nat.pow_dvd_pow t (by omega)) (Nat.dvd_trans ht (residual_dvd ..))
  rcases hh with hh|⟨hh,_⟩
  · exact Nat.dvd_trans hh (Nat.dvd_lcm_left ..)
  exact Nat.dvd_trans (Nat.pow_dvd_pow t (by omega)) (Nat.dvd_trans hh (Nat.dvd_lcm_right ..))

theorem joint_intersect {a₀ : Nat} (hl : ∃ i,t^i∣x ∧ n≤a₀*i)
    (hr : ∃ i,t^i∣y ∧ n≤b*i) :
    ∃ i,t^i∣Nat.gcd x y ∧ n≤(a₀+b)*i := by
  obtain ⟨u,hu,hl⟩ := hl
  obtain ⟨v,hv,hr⟩ := hr
  refine ⟨min u v,Nat.dvd_gcd (Nat.dvd_trans (Nat.pow_dvd_pow _ (min_le_left _ _)) hu)
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (min_le_right _ _)) hv),?_⟩
  rcases le_total u v with h|h
  · rw [min_eq_left h]
    exact le_trans hl (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  rw [min_eq_right h]
  exact le_trans hr (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

theorem JointPrecise.full_shared (h : JointPrecise p q z k b c u) (hp : 0<p) :
    a (z-1)<jointStepShare p q z^((4*(jointLimit z k+1)+4*z.log2+8)*8) := by
  have hy : 0<jointStepShare p q z := Nat.gcd_pos_of_pos_left _ (joint_both_pos hp)
  have hv := joint_factor_compose h.1 hy
    (d:=4*(jointLimit z k+1)+4*z.log2+8)
    (fun _ ht=>joint_intersect (h.full ht).shared (h.full ht).top)
  rw [Nat.pow_mul]
  exact lt_of_lt_of_le h.2.2.1 (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pow_pos hy) hv) _)

theorem JointPrecise.full_left (h : JointPrecise p q z k b c u) (hp : 0<p) :
    a (z-1)<jointStepPart p q z^((4*(jointLimit z k+1)+8)*8) := by
  have hy : 0<jointStepPart p q z := Nat.gcd_pos_of_pos_left _ (joint_step_pos hp)
  have hv : jointPaidFund p q z k b c u∣jointStepPart p q z^(4*(jointLimit z k+1)+8) := by
    apply joint_factor_compose h.1 hy
    intro t ht
    refine joint_intersect ?_ (h.full ht).top
    obtain ⟨_,_,_,_,_,_,_,hl,_,_,_,hi,_⟩ := h.full ht
    exact ⟨_,hi.step_dvd,hl⟩
  rw [Nat.pow_mul]
  exact lt_of_lt_of_le h.2.2.1 (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pow_pos hy) hv) _)

end A211384Rounding
#print axioms A211384Rounding.JointExact.top
#print axioms A211384Rounding.joint_intersect
#print axioms A211384Rounding.JointPrecise.full_shared
#print axioms A211384Rounding.JointPrecise.full_left
