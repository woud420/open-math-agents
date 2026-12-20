import A211384Track22FiniteJointLossProduct

/-!
# An almost-polynomial common divisor in the two earlier multiplier collections
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointBoth (p q z : Nat) := Nat.gcd (jointStepLcm p z) (jointStepLcm q z)

theorem joint_both_pos (hp : 0<p) : 0<jointBoth p q z :=
  Nat.gcd_pos_of_pos_left _ (joint_step_pos hp)

theorem JointExact.shared (h : JointExact p q z k b c u t n) :
    ∃ x, t^x∣jointBoth p q z ∧ n≤(4*(jointLimit z k+1)+4*z.log2)*x := by
  obtain ⟨_,_,_,_,_,_,_,hl,hr,_,_,hi,hj,_⟩ := h
  let x := jointLeft z k b t n
  let y := jointRight z (jointOther z) t n
  refine ⟨min x y,Nat.dvd_gcd (Nat.dvd_trans (Nat.pow_dvd_pow _ (min_le_left _ _)) hi.step_dvd)
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (min_le_right _ _)) hj.step_dvd),?_⟩
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    exact le_trans hl (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  rw [min_eq_right h]
  exact le_trans hr (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

theorem JointPrecise.shared (h : JointPrecise p q z k b c u) (hp : 0<p) :
    a (z-1)<jointBoth p q z^((4*(jointLimit z k+1)+4*z.log2)*8) := by
  have hv := joint_factor_compose h.1 (joint_both_pos (q:=q) (z:=z) hp)
    (d:=4*(jointLimit z k+1)+4*z.log2) (fun _ ht=>(h.full ht).shared)
  rw [Nat.pow_mul]
  exact lt_of_lt_of_le h.2.2.1 (Nat.pow_le_pow_left (Nat.le_of_dvd
    (Nat.pow_pos (joint_both_pos hp)) hv) _)

theorem JointPrecise.left (h : JointPrecise p q z k b c u) (hp : 0<p) :
    a (z-1)<jointStepLcm p z^(4*(jointLimit z k+1)*8) := by
  have hv : jointPaidFund p q z k b c u∣jointStepLcm p z^(4*(jointLimit z k+1)) := by
    apply joint_factor_compose h.1 (joint_step_pos hp)
    intro t ht
    obtain ⟨_,_,_,_,_,_,_,hl,_,_,_,hi,_⟩ := h.full ht
    exact ⟨_,hi.step_dvd,hl⟩
  rw [Nat.pow_mul]
  exact lt_of_lt_of_le h.2.2.1 (Nat.pow_le_pow_left (Nat.le_of_dvd
    (Nat.pow_pos (joint_step_pos hp)) hv) _)

end A211384Rounding
#print axioms A211384Rounding.joint_both_pos
#print axioms A211384Rounding.JointExact.shared
#print axioms A211384Rounding.JointPrecise.shared
#print axioms A211384Rounding.JointPrecise.left
