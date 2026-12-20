import A211384Track22FiniteJointLossTernEleven

/-!
# The exceptional seven through nineteen support via a nested comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_tern_small19 (h : Prior n) (hn : 3*x≤n)
    [Fact (10000≤x)] (hr : JointTern x 7) (hs : JointTern x 11)
    (ht : JointTern x 13) (hu : JointTern x 17) (hv : JointTern x 19) :
    8*jointTernCost x 7 11 13 17 19≤a (3*x-1)^2 := by
  have h₁ := h.joint_tern_legs hn hr hs hr (k:=3) (m:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hr.great (by decide)) (hs.great (by decide))
  have hh := Fact.out (p:=10000≤x)
  have h₂ := h.product (by decide : 0<3) (by decide : 0<3) ht.pos
    (Or.inl (by decide)) (by have := ht.eq;omega)
  have h₃ := h.span_cover (k:=9) (m:=2) (u:=3*(3*jointTern x 13))
    (v:=3*jointTern x 19) (w:=jointTern x 11) (by decide) (by decide) (by decide)
    (by have := ht.pos;omega) (by have := hv.pos;omega)
    (by have := hs.lt ht (by decide);omega) (hv.move hs (by decide))
    (by have := ht.eq;omega) (by have := hv.eq;omega) hn
  have h₄ : a (3*jointTern x 13)*a (3*jointTern x 17)*a (3*jointTern x 19) ≤
      a (3*x-1)*a (jointTern x 11)*a (jointTern x 13) := by
    have hj := le_trans (Nat.mul_le_mul_left (a (3*jointTern x 13))
      (term_mono (show 3*jointTern x 17≤3*jointTern x 13 by
        have := ht.lt hu (by decide);omega))) h₂
    apply le_trans (Nat.mul_le_mul_right _ hj)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ h₃
  have h₅ := le_trans (by decide : 8≤a 10) (term_mono (le_trans (by decide)
    (hu.great (by decide))))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (positive (Nat.zero_lt_of_lt hr.pos)) (positive (Nat.zero_lt_of_lt hs.pos)))
    (positive (Nat.zero_lt_of_lt ht.pos))) (Nat.mul_pos
    (positive (Nat.zero_lt_of_lt hu.pos)) (positive (Nat.zero_lt_of_lt hv.pos))))
  simp only [←quot 3] at h₁ h₄
  unfold jointTernCost jointTernQ
  rw [Nat.pow_two]
  have h₇ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₄)
    (le_trans h₅ (Nat.le_mul_of_pos_right _ (positive (Nat.zero_lt_of_lt hv.pos))))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans h₇ (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_tern_small19
