import A211384Track22FiniteJointLossMildJumpFinal

/-!
# A jump and a forced congruence within three predecessor steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointJump (m : Nat) :=
  ∃ d, d<m ∧ m≤d+3 ∧ 27*a (d-1)<a d ∧ a d=modulus d

theorem joint_jump_short (hm : 27≤m) (he : a m≤2*a (m-1))
    (hl : 43690*a (5*(m/5))<a m) :
    2≤m%5 ∧ JointJump m := by
  have hi := Nat.mod_add_div m 5
  have hu := Nat.mod_lt m (by decide : 0<5)
  have h₁ : 5*(m/5)<m-1 := by
    by_contra! h₁
    have := term_mono h₁
    omega
  refine ⟨by omega,?_⟩
  by_contra! hn
  have h₂ : ∀ d,d<m → m≤d+3 → a d≤27*a (d-1) := by
    intro d hd hh
    by_contra! h₅
    exact hn ⟨d,hd,hh,h₅,high_reset (by omega) (by omega)⟩
  have h₃ := h₂ (m-1) (by omega) (by omega)
  have h₄ := h₂ (m-2) (by omega) (by omega)
  have h₅ := h₂ (m-3) (by omega) (by omega)
  have h₆ := term_mono (by omega : m-3-1≤5*(m/5))
  rw [show m-1-1=m-2 by omega] at h₃
  rw [show m-2-1=m-3 by omega] at h₄
  omega

theorem Peak.joint_jump_short (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q) :
    2≤(q*(z/5))%5 ∧ JointJump (q*(z/5)) := by
  have hu : q=41 ∨ q=43 ∨ q=47 := by
    have ht := h.joint_cap_six hz hs hf hh hd ho hc h₅
    unfold JointCapSix at ht
    omega
  have h₁ := h.joint_reset_low hz hs hf hh hd ho hc h₅ hq
  have hm : 27≤q*(z/5) := le_trans (by decide : 27≤41)
    (le_trans hq (Nat.le_mul_of_pos_right _ (by clear * - hz;omega)))
  apply A211384Rounding.joint_jump_short hm h₁
  have hl := Nat.mul_div_le (q*(z/5)) 5
  have hi : q*(z/5)<5*((q*(z/5))/5)+5 := by clear * - q z;omega
  rcases hu with rfl|hu
  · exact h.joint_jump_forty hz hs hf hh hd ho hc h₅ hl hi
  exact h.joint_jump_final hz hs hf hh hd ho hc h₅ hl hi hu

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_jump_short
