import A211384Track22FiniteJointLossMildFoldCycle

/-!
# Two consecutive odd shifts of the binary drop
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointBridge (q z r s : Nat) :=
  ∃ b, ¬2∣b ∧ q<b*r ∧ b*s≤q ∧ b*r≤z

theorem JointBridge.index (h : JointBridge q z r s)
    (hr : JointOrbitPoint z r) (hs : JointOrbitPoint z s) :
    ∃ b,0<b ∧ ¬2∣b ∧ q*(z/r)≤b*(z-1) ∧ b*(z-1)≤q*(z/s) := by
  obtain ⟨b,ho,hr',hs',hb⟩ := h
  have h₁ := Nat.mul_le_mul_right (z/r) hr'
  rw [Nat.succ_mul,Nat.mul_assoc b,←hr.ind] at h₁
  have h₂ := Nat.mul_le_mul_right (z/s) hs'
  rw [Nat.mul_assoc,←hs.ind] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right (le_trans hb (le_of_eq (hr.ind.trans (Nat.mul_comm ..)))) hr.pos
  exact ⟨b,by omega,ho,by rw [Nat.mul_sub,Nat.mul_one];omega,by rw [Nat.mul_sub,Nat.mul_one];omega⟩

theorem Peak.joint_bridge (h : Peak 2 q z) (hz : 27≤z)
    (hr : JointOrbitPoint z r) (hs : JointOrbitPoint z s)
    (he : JointBridge q z r s) :
    Q 2 (z-1)*jointOrbitTerm q z r≤Q 2 z*jointOrbitTerm q z s := by
  obtain ⟨b,hb,ho,hl,hu⟩ := he.index hr hs
  have h₁ := h.joint_orbit_point hs
  exact le_trans (h.before.origin_join (by decide : 0<2) (by omega : 1<z-1)
    hb (.inr ho) hl (Nat.mul_le_mul_left 2 hu) h₁.1) h₁.2

theorem Peak.joint_bridge_bound (h : Peak 2 q z) (hz : 27≤z)
    (hr : JointOrbitPoint z r) (hs : JointOrbitPoint z s) (ht : JointOrbitPoint z t)
    (he : JointBridge q z r s) (hf : JointBridge q z s t) (hl : r≤2*t) :
    Q 2 (z-1)^2≤Q 2 z^3 := by
  have h₁ := Nat.mul_le_mul (h.joint_bridge hz hr hs he) (h.joint_bridge hz hs ht hf)
  have h₂ := Nat.mul_le_mul h₁ (h.joint_orbit_bridge ht hr hl)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (hr.term h) (hs.term h)) (ht.term h))
  exact le_trans (le_of_eq (by ring)) (le_trans h₂ (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_bridge
#print axioms A211384Rounding.Peak.joint_bridge_bound
