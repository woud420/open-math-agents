import A211384Track22FiniteJointLossMildThree

/-!
# A second rise from the third quotient when the second prime is at least five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild_lift (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 5≤q) :
    a (2*z)<7*Q q z := by
  let i := (2*z+2)/3
  have hi : 1< i ∧ i≤z-1 ∧ z≤2*i ∧ 2*z≤3*i ∧ 3*(2*i)≤5*z-1 := by unfold i;omega
  have hn := Nat.mul_le_mul_right z hq
  have hv := Nat.le_mul_of_pos_left (q*z) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hv
  have h₁ := h.before.origin_join (by decide : 0<3) hi.1 (by decide : 0<2)
    (.inl (by decide)) hi.2.2.1 (by omega : 3*(2*i)≤q*z-1) (by omega)
  have h₂ := (h.area_short hz hs hf hh).fall (h.crossing (by omega))
    (by have := step_base_size (by omega : 26≤z);omega) hd
  have h₃ := term_mono hi.2.2.2.1
  rw [←quot 3 i] at h₃
  apply Nat.lt_of_mul_lt_mul_right (a:=a z)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h₃)
  rw [Nat.mul_assoc 7,quot q z]
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul
    (term_mono hi.2.1) h₁)) (h₂.jump h)

theorem Peak.joint_mild_five (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 5≤q) :
    a (z-1)^5<14*a (q*z) := by
  have h₁ := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₁
  have h₂ := h.joint_mild_lift hz hs hf hh hd hq
  rw [←quot] at h₂
  have h₃ := slot_gcd h
  have h₄ : a (z-1)≤2*Q 2 z := by omega
  have h₅ := Nat.mul_lt_mul_of_pos_right h₂ (positive (by omega : 0<z))
  rw [Nat.mul_assoc 7,quot q z] at h₅
  rw [show a (z-1)^5=a (z-1)*a (z-1)^2*a (z-1)^2 by ring]
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₁.le) h₁.le)
  apply lt_of_le_of_lt (le_of_eq (show _=2*(Q 2 z*a z*a z) by ac_rfl))
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_lift
#print axioms A211384Rounding.Peak.joint_mild_five
