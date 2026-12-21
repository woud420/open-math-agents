import A211384Track22FiniteJointLossMildJumpHigh

/-!
# Composite charge beyond the first two small divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_jump_large (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d)
    (ht : d<q*(z/5)) :
    a (d/2)*a (z-1)<8748*a d := by
  have h₀ := h.joint_jump_high hz hd h₅ hq he
  have h₁ := (h.high_slot (by clear * - hz;omega) hs hf hh).1
  have h₂ : q≤47 := by
    have hm := h.joint_cap_six hz hs hf hh hd ho hc h₅
    unfold JointCapSix at hm;omega
  have h₃ := Nat.mul_le_mul_right (z/5) h₂
  have h₄ := Nat.mul_div_cancel' h₅
  have h₅' := term_mono (by clear * - h₁ ht h₃ h₄;omega : d/2≤7*(z-1))
  rw [Nat.mul_comm (a (d/2))]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h₅') h₀

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_jump_large
