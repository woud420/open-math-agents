import A211384Track22FiniteJointLossMildMarginCharge

/-!
# Two strict inequalities at the last large jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_margin_both (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5)) :
    a (d/2)*jointMargin z^2<a d ∧
    a (d/2)*a (3*(z-1))*jointMargin z<a d*a z := by
  have hm : q≤47 := by
    have hm := h.joint_cap_six hz hs hf hh hd ho hc h₅
    unfold JointCapSix at hm;omega
  have hx := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hx
  have h₁ := h.joint_jump_binary hz hd h₅ hq he
  have h₂ := h.joint_margin_half hz (h.joint_fold_support hz hs hf hh ho hc h₅) hm ht
  obtain ⟨_,hu,hv⟩ := h.joint_margin_low hz hs hf hh ho hc h₅
  have h₃ := Nat.mul_le_mul_right (a (z-1)) hd.le
  rw [Nat.mul_assoc,←Nat.pow_two,Nat.mul_assoc,quot] at h₃
  have h₄ := le_trans h₃ (Nat.mul_le_mul_left _ (term_mono (by omega : 2*(z-1)≤3*(z-1))))
  exact ⟨joint_margin_charge h₁ h₂ h₄ hv,joint_margin_cut h₁ h₂ (positive (by omega)) hx.le hu⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_both
