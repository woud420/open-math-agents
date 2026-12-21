import A211384Track22FiniteJointLossMildFoldFirst

/-!
# The second and third pairings for a clustered prime support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_fold_second (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x r) (hs : JointFoldRow x s) (ht : JointFoldRow x t)
    (hu : JointFoldRow x u) (hv : JointFoldRow x v)

    (ho : ¬2∣s) (hl : 11≤r ∨ r=7) (hi : r<s) (hj : 13≤s) (hk : 29≤t)
    (hh : t<u) (ha : 5*s≤4*v) :
    JointFoldPaid x r s t u v := by
  have h₁ := h.joint_fold_same hx hn hr hs hl (by omega) hi (by omega)
  have h₂ := h.joint_fold_narrow hx hn ht hu (by omega) hh.le
  have h₃ := h.joint_fold_mid hx hn hv hs ho ha hj
  unfold JointFoldPaid
  exact le_trans (joint_fold_mix (positive (by omega)) h₁ h₂ h₃)
    (le_of_eq (by ac_rfl))

theorem Prior.joint_fold_long (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x r) (hv : JointFoldRow x v)
    (hl : r=7 ∨ 11≤r) (heq : r≠15) (hr' : r≤v) (hv' : 37≤v) :
    jointFold x r*jointFold x v≤a (2*x)*jointFoldBase x r := by
  have h₀ {m : Nat} (hm : 0<m) (h₁ : 5*r≤m*v) (h₂ : 5*m<r) (h₃ : m≤5) :=
    le_trans (h.joint_fold_pair hx (by omega : 2*x≤n) hr hv hr
      (by decide : 0<5) hm (.inl (by decide))
      (by omega) h₁ (by omega) (by omega) (by omega)) (Nat.mul_le_mul_right _
        (term_mono (show 2*x-1≤2*x by omega)))
  by_cases he : 26≤r
  · exact h.joint_fold_narrow hx hn hr hv he hr'
  by_cases he : 21≤r
  · exact h₀ (by decide : 0<4) (by omega) (by omega) (by decide)
  by_cases he : 16≤r
  · exact h₀ (by decide : 0<3) (by omega) (by omega) (by decide)
  by_cases he : 11≤r
  · have hp : r≤14 := by omega
    exact h₀ (by decide : 0<2) (by omega) (by omega) (by decide)
  exact h₀ (by decide : 0<1) (by omega) (by omega) (by decide)

theorem Prior.joint_fold_third (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x r) (hs : JointFoldRow x s) (ht : JointFoldRow x t)
    (hv : JointFoldRow x v)

    (ho : ¬2∣t) (hl : 11≤r ∨ r=7) (heq : r≠15) (hj : 29≤s) (hk : s<t)
    (hh : t<u) (hv' : 37≤v) (hr' : r≤v) :
    JointFoldPaid x r s t u v := by
  have h₁ := h.joint_fold_long hx hn hr hv (by omega) heq hr' hv'
  have h₂ := h.joint_fold_narrow hx hn hs ht (by omega) hk.le
  have h₃ := h.joint_fold_high hx hn ht ho hh.le (by omega)
  unfold JointFoldPaid
  exact le_trans (le_of_eq (by ac_rfl))
    (joint_fold_deep (positive (by omega)) h₁ h₂ h₃)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_fold_second
#print axioms A211384Rounding.Prior.joint_fold_third
