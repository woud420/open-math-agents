import A211384Track22FiniteJointLossMildBridgePair

/-!
# A gap test using only the ratio of the two deletion sizes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_bridge_shift (hr : 0<r) (hz : q+2*r≤z)
    (he : (q+2*r)*s≤q*r) :
    JointBridge q z r s := by
  obtain ⟨b,hb,ho,hl,hu⟩ : ∃ b,0<b ∧ ¬2∣b ∧ q/r<b ∧ b≤q/r+2 :=
    ⟨2*((q/r+1)/2)+1,by omega,by omega,by omega,by omega⟩
  have h₁ := Nat.mul_le_mul_right r hu
  rw [Nat.add_mul] at h₁
  have h₂ := Nat.div_mul_le_self q r
  have h₃ : b*r≤q+2*r := by omega
  have h₄ : b*s≤q := by
    apply Nat.le_of_mul_le_mul_right _ hr
    rw [Nat.mul_right_comm]
    exact le_trans (Nat.mul_le_mul_right _ h₃) he
  exact ⟨b,ho,(Nat.div_lt_iff_lt_mul hr).mp hl,h₄,h₃.trans hz⟩

theorem Peak.joint_bridge_shift (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (hr : JointOrbitPoint z r) (hs' : JointOrbitPoint z s) (ht : JointOrbitPoint z t)
    (hi : q+2*r≤z) (hl : r≤2*t)
    (h₁ : (q+2*r)*s≤q*r) (h₂ : (q+2*s)*t≤q*s) : False := by
  have h₀ : s≤r := by
    by_contra! hm
    have h₃ := Nat.mul_le_mul_left q hm.le
    have h₄ := Nat.mul_lt_mul_of_pos_right
      (by have := hr.pos;omega : q<q+2*r) hs'.pos
    omega
  exact h.joint_bridge_pair hz hs hf hh hd ho hc hr hs' ht
    (A211384Rounding.joint_bridge_shift hr.pos hi h₁) (A211384Rounding.joint_bridge_shift hs'.pos (by omega) h₂) hl

end A211384Rounding
#print axioms A211384Rounding.joint_bridge_shift
#print axioms A211384Rounding.Peak.joint_bridge_shift
