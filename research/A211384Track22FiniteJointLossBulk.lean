import A211384Track22FiniteJointLossBroad
import A211384Track22FiniteJointLossModerate
import A211384Track22FiniteJointLossTransit

/-!
# Large prime powers also occur when at most sixteen times the requirement covers the previous term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_wide_plenty (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<16*requirement p q z)
    (hg : JointScale p p z k b)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hc : 0<c) (ht : (c*z^u*z^u)^64≤a (z-1)) :
    a (z-1)<jointPaidFund p q z k b c u^8 := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hv := (h.joint_mixed hz hs hf)
  obtain ⟨hj',h₁,_,hk,h₂,h₃,hb⟩ := hg
  have he := h.before.joint_wide_savings h.base hn hj' hk (by omega) h₃
  have hy := h.before.joint_unbounded h.base hn hj' (joint_other h.base hj').2
  apply joint_wide_room (requirement_pos hp' hq' (by omega : 0<z)) _
    (h.before.joint_tax_small h.base hn hj rfl (h.before.joint_new_pay_cost hn h.base hj' ht))
    (h.before.joint_mixed_budget hp hv h.base hn h₁ h₂) he hy hh
  exact joint_fund_pos hp' hq' (by omega : 0<z) (joint_new_pos hc)

theorem Peak.joint_wide_exact (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hg : JointScale p p z k b)
    (hc : 0<c) (ht : IsPrime t) (hn : 0<n) (he : t^n∣jointPaidFund p q z k b c u) :
    JointExact p q z k b c u t n := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨i,j,hi,hj,hl,hd⟩ := joint_allocation hp hq h.base ha hb hg (joint_other h.base hg.1).1
    (joint_new_pos hc) ht hn he
  have hx := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz' hi.1 hj.1)
    (requirement_pos hp' hq' hz')
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := joint_part_size h.base ht hn b (jointOther z) k
  have h₆ : 0<jointPart z k b (jointOther z) t n := by omega
  have hm := joint_marked hp' hq' hi.1 hj.1 (Nat.one_lt_pow h₆.ne' ht.large) hd
  have hr := Nat.dvd_trans hd (corner_restrict hx hx (Nat.dvd_refl _)
    (show jointNewPay z c∣jointTax p q z (jointNewPay z c) u 811008 from Nat.dvd_mul_right ..))
  rw [jointNewPay,Nat.mul_comm _ c] at hm hr
  have hv := Nat.pow_pos (Nat.lcmUpto_pos (jointTall z)) (n:=4)
  have hu := joint_carry_marked hp' hq' hi.1 hj.1 hc hv ht h₆ hm
  have hw := joint_carry hx hc hv ht h₆ hr
  rw [joint_value_pow] at hu hw
  change t^jointSaved z k b t n∣_ at hw
  obtain ⟨hr',hs',hl'⟩ := joint_gross hp' hq' hz' hi.1 hj.1 (Nat.dvd_refl _) hw
  have ho : 0<jointSaved z k b t n := by unfold jointSaved;omega
  have h₇ : n≤2*jointSaved z k b t n := by unfold jointSaved;omega
  exact ⟨i,j,ht,hn,h₁,h₂,lt_of_lt_of_le (joint_exp_lt ht _) (Nat.pow_le_pow_right
      (Nat.zero_lt_of_lt ht.large) (by unfold jointSaved;omega)),h₃,h₄,h₇,by omega,
    hi,hj,hl,hr',hs',hl',hu,h.joint_mixed_quarter (h.joint_mixed hz hs hf)
      hi.1 hj.1 hi.2.2.1 ht (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega))
        (Nat.dvd_trans hr' (residual_dvd ..)))⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_wide_plenty
#print axioms A211384Rounding.Peak.joint_wide_exact
