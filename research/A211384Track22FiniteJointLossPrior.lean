import A211384Track22FiniteJointLossStages

/-!
# A common prime is mandatory even when the requirement stays small
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_steps (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    requirement p q z∣jointStepShare p q z^jointStages p q z ∧
    lossDiv p q z∣jointStepShare p q z^jointStages p q z ∧
    slots p q z<jointStepShare p q z^jointStages p q z ∧
    2≤jointStepShare p q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have he := joint_steps_cover h.pair.left h.pair.right hz' ha hb
  have hv : lossDiv p q z∣jointStepShare p q z^jointStages p q z := by
    rw [need_greedy hp hq hz']
    exact Nat.dvd_trans (residual_dvd ..) he
  have hl : 0<jointStepShare p q z := Nat.gcd_pos_of_pos_left _ (joint_both_pos hp)
  refine ⟨he,hv,le_trans (corner_slot_limit h.pair.left.large h.pair.right.large hz')
    (Nat.le_of_dvd (Nat.pow_pos hl) he),?_⟩
  by_contra! hu
  have := h.big
  rw [show jointStepShare p q z=1 by omega,Nat.one_pow] at hv
  have := Nat.eq_one_of_dvd_one hv
  omega

theorem joint_steps_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hn : ¬Nat.Prime z)
    (he : ¬requirement p q z∣jointStepShare p q z^jointStages p q z ∨
      jointStepShare p q z^jointStages p q z≤slots p q z ∨
      jointStepShare p q z≤1) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨hu,_,hv,hw⟩ := h.joint_steps hz hs hf
  exact he.elim (fun he=>he hu) (fun he=>he.elim hv.not_ge (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_steps
#print axioms A211384Rounding.joint_steps_descent
