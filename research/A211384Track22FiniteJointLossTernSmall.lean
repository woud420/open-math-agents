import A211384Track22FiniteJointLossTernLegs

/-!
# The four remaining supports containing both five and seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_tern_five
    [Fact (10000≤x)] (hr : JointTern x 5) (hs : JointTern x s) (ht : JointTern x t)
    (hu : JointTern x u) (hv : JointTern x v) (h₀ : u<v) (hh : 17≤v) (hw : v≤23)
    (h₁ : a (3*jointTern x 5)*a (3*jointTern x t)≤a (3*x-1)*a (jointTern x s))
    (h₂ : a (3*jointTern x s)*a (3*jointTern x u)≤a (3*x-1)*a (jointTern x t)) :
    8*jointTernCost x 5 s t u v≤a (3*x-1)^2 := by
  have h₃ := hv.move hr (k:=3) (m:=1) (by omega)
  rw [Nat.one_mul] at h₃
  have h₄ := le_trans (by decide : 8≤a 10) (term_mono (le_trans (by decide)
    (hu.great (le_trans h₀.le hw))))
  apply le_trans (le_of_eq (show 8*jointTernCost x 5 s t u v=8*jointTernCost x 5 t s u v
    by unfold jointTernCost;ac_rfl))
  apply joint_tern_dual hr ht hs hu hv h₁ h₂
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₄) (term_mono h₃))
  exact le_trans (le_of_eq (by ac_rfl))
    (Nat.le_mul_of_pos_right _ (positive (Nat.zero_lt_of_lt hv.pos)))

theorem Prior.joint_tern_small7 (h : Prior n) (hn : 3*x≤n)
    [Fact (10000≤x)] (hr : JointTern x 5) (hs : JointTern x 7) (ht : JointTern x t)
    (hu : JointTern x u) (hv : JointTern x v)
    (hh : (t=11 ∧ (u=13 ∨ u=17)) ∨ (t=13 ∧ u=17)) (hu' : u<v) (hv' : v≤19) (hl : 17≤v) :
    8*jointTernCost x 5 7 t u v≤a (3*x-1)^2 := by
  apply joint_tern_five hr hs ht hu hv hu' hl (by omega)
  · exact h.joint_tern_legs hn hr ht hs (k:=5) (m:=2) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)
      (hr.great (by decide)) (ht.great (by omega))
  by_cases he : t=11
  · exact h.joint_tern_legs hn hs hu ht (k:=5) (m:=3) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)
      (hs.great (by decide)) (hu.great (by omega))
  exact h.joint_tern_legs hn hs hu ht (k:=6) (m:=3) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)
    (hs.great (by decide)) (hu.great (by omega))

end A211384Rounding
#print axioms A211384Rounding.joint_tern_five
#print axioms A211384Rounding.Prior.joint_tern_small7
