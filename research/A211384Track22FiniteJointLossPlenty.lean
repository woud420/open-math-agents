import A211384Track22FiniteJointLossMagnitude

/-!
# The surplus divisor is large with both logarithmic thresholds and the fourth-power fee
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointPaidFund (p q z k b c u : Nat) :=
  jointSurplus p q z k b (jointOther z) (jointNewPay z c) u

theorem joint_new_pos (hc : 0<c) : 0<jointNewPay z c :=
  Nat.mul_pos (Nat.pow_pos (Nat.lcmUpto_pos _)) hc

theorem Peak.joint_plenty (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p p z k b)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hc : 0<c) (ht : (c*z^u*z^u)^64≤a (z-1)) :
    a (z-1)<jointPaidFund p q z k b c u^8 := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  obtain ⟨hj',h₁,_,hk,h₂,h₃,hb⟩ := hg
  have he := h.before.joint_savings h.base hn hj' hk (by omega) h₃
  have hy := h.before.joint_unbounded h.base hn hj' (joint_other h.base hj').2
  apply joint_surplus_room (requirement_pos hp' hq' (by omega : 0<z)) _
    (h.before.joint_tax_small h.base hn hj rfl (h.before.joint_new_pay_cost hn h.base hj' ht))
    (h.before.joint_budget hp (corner_four_lift hv _) h.base hn h₁ h₂) he hy
  · exact lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (corner_slot_limit hp.large hq.large (by omega)))
  exact joint_fund_pos hp' hq' (by omega : 0<z) (joint_new_pos hc)

end A211384Rounding
#print axioms A211384Rounding.joint_new_pos
#print axioms A211384Rounding.Peak.joint_plenty
