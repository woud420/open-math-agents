import A211384Track22FiniteJointLossMildJumpShort

/-!
# Tracking the last large jump on the projected row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_jump_coarse {m : Nat} (hm : 27≤m) (he : a m≤2*a (m-1))
    (hl : 43690*a (5*(m/5))<a m) :
    ∃ d,5*(m/5)<d ∧ d<m ∧ m≤d+3 ∧ 27*a (d-1)<a d ∧ a d=modulus d ∧ a m≤1458*a d := by
  have hi := Nat.mod_add_div m 5
  have hu := Nat.mod_lt m (by decide : 0<5)
  have h₁ := (joint_jump_short hm he hl).1
  by_cases ha : 27*a (m-1-1)<a (m-1)
  · exact ⟨m-1,by omega,by omega,by omega,ha,high_reset (by omega) (by omega),by omega⟩
  have h₂ : a m≤54*a (m-2) := by rw [show m-1-1=m-2 by omega] at ha;omega
  have h₃ : 5*(m/5)<m-2 := by
    by_contra! h
    have := term_mono h
    omega
  by_cases hb : 27*a (m-2-1)<a (m-2)
  · exact ⟨m-2,by omega,by omega,by omega,hb,high_reset (by omega) (by omega),by omega⟩
  have h₄ : a m≤1458*a (m-3) := by rw [show m-2-1=m-3 by omega] at hb;omega
  have h₅ : 5*(m/5)<m-3 := by
    by_contra! h
    have := term_mono h
    omega
  have h₆ := term_mono (by omega : m-3-1≤5*(m/5))
  have h₇ : 27*a (m-3-1)<a (m-3) := by omega
  exact ⟨m-3,h₅,by omega,by omega,h₇,high_reset (by omega) (by omega),h₄⟩

theorem Peak.joint_jump_coarse (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q) :
    let m:=q*(z/5)
    ∃ d,5*(m/5)<d ∧ d<m ∧ m≤d+3 ∧ 27*a (d-1)<a d ∧ a d=modulus d ∧ a m≤1458*a d := by
  have hu : q=41 ∨ q=43 ∨ q=47 := by
    have ht := h.joint_cap_six hz hs hf hh hd ho hc h₅
    unfold JointCapSix at ht
    omega
  have h₁ := h.joint_reset_low hz hs hf hh hd ho hc h₅ hq
  have hm : 27≤q*(z/5) := le_trans (by decide : 27≤41)
    (le_trans hq (Nat.le_mul_of_pos_right _ (by clear * - hz;omega)))
  apply A211384Rounding.joint_jump_coarse hm h₁
  have hl := Nat.mul_div_le (q*(z/5)) 5
  have hi : q*(z/5)<5*((q*(z/5))/5)+5 := by clear * - q z;omega
  rcases hu with rfl|hu
  · exact h.joint_jump_forty hz hs hf hh hd ho hc h₅ hl hi
  exact h.joint_jump_final hz hs hf hh hd ho hc h₅ hl hi hu

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_jump_coarse
