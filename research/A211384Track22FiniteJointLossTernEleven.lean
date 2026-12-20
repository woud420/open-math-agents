import A211384Track22FiniteJointLossTernSmall

/-!
# The two short supports with second deletion eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_tern_small11 (h : Prior n) (hn : 3*x≤n)
    [Fact (10000≤x)] (hr : JointTern x 5) (hs : JointTern x 11)
    (ht : JointTern x 13) (hu : JointTern x 17) (hv : JointTern x 19) :
    8*jointTernCost x 5 11 13 17 19≤a (3*x-1)^2 := by
  have h₁ := h.joint_tern_legs hn hr hu hs (k:=7) (m:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hr.great (by decide)) (hu.great (by decide))
  have h₂ := h.joint_tern_legs hn hs ht ht (k:=4) (m:=3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hs.great (by decide)) (ht.great (by decide))
  have h₃ := hv.move hr (k:=3) (m:=1) (by decide)
  rw [Nat.one_mul] at h₃
  have h₄ := le_trans (by decide : 8≤a 10) (term_mono (le_trans (by decide)
    (hu.great (by decide))))
  apply le_trans (le_of_eq (show 8*jointTernCost x 5 11 13 17 19=8*jointTernCost x 5 17 11 13 19
    by unfold jointTernCost;ac_rfl))
  apply joint_tern_dual hr hu hs ht hv h₁ h₂
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₄) (term_mono h₃))
  exact le_trans (le_of_eq (by ac_rfl))
    (Nat.le_mul_of_pos_right _ (positive (Nat.zero_lt_of_lt hv.pos)))

theorem Prior.joint_tern_small23 (h : Prior n) (hn : 3*x≤n)
    [Fact (10000≤x)] (hr : JointTern x 5) (hs : JointTern x 11)
    (ht : JointTern x 17) (hu : JointTern x 19) (hv : JointTern x 23) :
    8*jointTernCost x 5 11 17 19 23≤a (3*x-1)^2 := by
  apply joint_tern_five hr hs ht hu hv (by decide) (by decide) (by decide)
  · exact h.joint_tern_legs hn hr ht hs (k:=7) (m:=2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hr.great (by decide)) (ht.great (by decide))
  exact h.joint_tern_legs hn hs hu ht (k:=5) (m:=3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hs.great (by decide)) (hu.great (by decide))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_tern_small11
#print axioms A211384Rounding.Prior.joint_tern_small23
