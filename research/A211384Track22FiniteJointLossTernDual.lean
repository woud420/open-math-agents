import A211384Track22FiniteJointLossTernHigh

/-!
# Combining two paired comparisons using different lower denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointTern.great (h : JointTern x r) [Fact (10000≤x)] (hr : r≤23) :
    800≤jointTern x r := by
  have hx := Fact.out (p:=10000≤x)
  have hv := Nat.mul_le_mul_right (jointTern x r) hr
  rw [h.eq] at hv
  omega

theorem joint_tern_dual {j l : Nat}
    (hr : JointTern x r) (hs : JointTern x s) (ht : JointTern x t)
    (hu : JointTern x u) (hv : JointTern x v)
    (h₁ : a (3*jointTern x r)*a (3*jointTern x s)≤a (3*x-1)*a (jointTern x j))
    (h₂ : a (3*jointTern x t)*a (3*jointTern x u)≤a (3*x-1)*a (jointTern x l))
    (h₃ : 8*(a (jointTern x j)*a (jointTern x l))*a (3*jointTern x v)≤
      a (jointTern x r)*a (jointTern x s)*a (jointTern x t)*a (jointTern x u)*a (jointTern x v)) :
    8*jointTernCost x r s t u v≤a (3*x-1)^2 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (positive (Nat.zero_lt_of_lt hr.pos)) (positive (Nat.zero_lt_of_lt hs.pos)))
    (positive (Nat.zero_lt_of_lt ht.pos))) (positive (Nat.zero_lt_of_lt hu.pos)))
    (positive (Nat.zero_lt_of_lt hv.pos)))
  simp only [←quot 3] at h₁ h₂ h₃
  unfold jointTernCost jointTernQ
  apply le_trans _ (Nat.mul_le_mul_left _ h₃)
  rw [Nat.pow_two]
  have h₄ := Nat.mul_le_mul_right (8*(Q 3 (jointTern x v)*a (jointTern x v)))
    (Nat.mul_le_mul h₁ h₂)
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans h₄ (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.joint_tern_dual
