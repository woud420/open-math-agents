import A211384Track22FiniteJointLossMildFoldCases

/-!
# The remaining pairings at three small central primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_fold_extra (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x r) (hs : JointFoldRow x s) (ht : JointFoldRow x t)
    (hu : JointFoldRow x u) (hv : JointFoldRow x v)
    (he : r=7 ∧ s=11 ∧ t=13 ∧ 17≤u ∧ 29≤v) :
    JointFoldPaid x r s t u v := by
  obtain ⟨rfl,rfl,rfl,hu',hv'⟩ := he
  have h₁ := h.joint_fold_same hx hn hr ht (by decide) (by decide) (by decide) (by decide)
  have h₂ := h.joint_fold_pair hx hn hs hu ht (by decide : 0<7) (by decide : 0<4)
    (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  have h₃ := h.joint_fold_low hx hn hv hs (by decide) (by omega)
  unfold JointFoldPaid
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul h₁ h₂) h₃) (le_of_eq (by ring)))

theorem Prior.joint_fold_edge (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x r) (hs : JointFoldRow x s) (ht : JointFoldRow x t)
    (hu : JointFoldRow x u) (hv : JointFoldRow x v)
    (he : r=13 ∧ s=17 ∧ t=19 ∧ 23≤u ∧ 29≤v) :
    JointFoldPaid x r s t u v := by
  obtain ⟨rfl,rfl,rfl,hu',hv'⟩ := he
  have h₁ := h.joint_fold_pair hx hn hr hs hs (by decide : 0<7) (by decide : 0<5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := h.joint_fold_pair hx (by omega : 2*x≤n) ht hu hr (by decide : 0<4)
    (by decide : 0<3) (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  have h₃ := h.joint_fold_mid hx hn hv ht (by decide) (by omega) (by decide)
  have h₄ := le_trans h₂ (Nat.mul_le_mul_right _ (term_mono (show 2*x-1≤2*x by omega)))
  unfold JointFoldPaid
  exact le_trans (joint_fold_mix (positive (by omega)) h₁ h₄ h₃) (le_of_eq (by ac_rfl))

theorem Prior.joint_fold_last (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x r) (hs : JointFoldRow x s) (ht : JointFoldRow x t)
    (hu : JointFoldRow x u) (hv : JointFoldRow x v)
    (he : 13≤s ∧ 21≤t ∧ 29≤u ∧ 31≤v ∧ 5*s≤4*u ∧ 5*t≤4*v)
    (ho : ¬2∣t) (hl : 11≤r ∨ r=7) (hi : r<s) (hj : s<t) :
    JointFoldPaid x r s t u v := by
  have h₁ := h.joint_fold_same hx hn hr hs hl (by omega) hi (by omega)
  have h₂ := h.joint_fold_pair hx (by omega : 2*x≤n) ht hu hs (by decide : 0<5)
    (by decide : 0<4) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)
  have h₃ := h.joint_fold_mid hx hn hv ht ho (by omega) (by omega)
  have h₄ := le_trans h₂ (Nat.mul_le_mul_right _ (term_mono (show 2*x-1≤2*x by omega)))
  exact joint_fold_mix (positive (by omega)) h₁ h₄ h₃

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_fold_extra
#print axioms A211384Rounding.Prior.joint_fold_edge
#print axioms A211384Rounding.Prior.joint_fold_last
