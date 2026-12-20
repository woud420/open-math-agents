import A211384Track22FiniteJointLossBound

/-!
# A simultaneous obstruction over the complete product of complementary prime supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_origin (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hb : 3≤b) (hc : 0<c) (he : 16*jointBill z b c d^4≤a (z-1)) :
    JointSupply p q z 202752 b c d := by
  let k := 202752
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  have hr := joint_fee_bound (p:=p) (q:=q) h.before h.base hn hj (show k=202752 from rfl) he
  by_contra! ht
  obtain ⟨_,hl,hr'⟩ := h.step_resets (by omega) (by omega) hs hf
  have hg := origin_joint_cap (b:=Nat.lcmUpto b) (d:=jointCost p q z k c d)
    hp hq (by omega) hl hr' fun _ _ hi hj=>of_not_not <|
      fun hx=>ht (joint_supply hp hq h.base hb hi hj hx)
  have hw := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (Nat.lcmUpto_pos _))
    (Nat.mul_pos (joint_fee_pos hp' hq' hc) (Nat.mul_pos (joint_far_pos hp') (joint_far_pos hq')))) hg
  change _≤(Nat.lcmUpto b)^(2*z.log2-1)*(jointFee p q z k c d*(jointFar p z*jointFar q z)) at hw
  rw [←Nat.mul_assoc] at hw
  exact Nat.not_lt_of_ge hr (origin_two_cost
    (h.before.joint_far hp hz hn hv) (h.before.joint_far hq hz hn hv)
    (lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (le_trans (corner_slot_limit hp.large hq.large
      (by omega)) hw))))

theorem joint_origin_eventual (b d m u : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c≤u*z^m → JointSupply p q z 202752 b c d := by
  obtain ⟨w,hw⟩ := slot_root_power (u^4) ((m+d+d+20*b)*4)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=2^11 := ⟨_,rfl⟩
  refine ⟨w+27+(2^a₀)^2,?_⟩
  intro p q z c h hz hs hf hh hc ht
  have h₁ : 2^a₀≤Nat.sqrt z := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];omega)
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) h₁
  have hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1 := by
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by rw [←ha₀];exact h₂))
  apply h.joint_origin (by omega) hs hf hh hj hb hc
  have hv := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
  rw [Nat.pow_mul,←Nat.mul_pow] at hv
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (joint_bill_le (by omega) ht) _))
  exact le_trans hv (term_mono (by have := Nat.sqrt_lt_self h.base;omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_origin
#print axioms A211384Rounding.joint_origin_eventual
