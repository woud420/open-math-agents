import A211384Track22FiniteJointLossMild7Swap

/-!
# The tight list with first six odd primes above three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_mild7_exact (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointMild7Index x 7) (hs : JointMild7Index x 11) (ht : JointMild7Index x 13)
    (hu : JointMild7Index x 17) (hv : JointMild7Index x 19) :
    17^5*(jointMild7Weight x 7*jointMild7Weight x 11*jointMild7Weight x 13*
      jointMild7Weight x 17*jointMild7Weight x 19*a x)≤a (5*x-1)^6 := by
  have h₁ := h.joint_mild7_near hx hn ht hs (by decide) (by decide) (by decide)
  have h₂ := h.joint_mild7_shift hx hn hs hu (by decide : 0<7) (by decide : 0<2)
    (by decide : 0<1) (by decide) (by decide)
  have h₃ := h.joint_mild7_shift hx hn hu hv (by decide : 0<7) (by decide : 0<2)
    (by decide : 0<2) (by decide) (by decide)
  have h₄ := h.joint_mild7_shift hx hn hv hr (by decide : 0<7) (by decide : 0<1)
    (by decide : 0<2) (by decide) (by decide)
  have h₅ := h.joint_mild7_shift hx hn hr ht (by decide : 0<2) (by decide : 0<2)
    (by decide : 0<3) (by decide) (by decide)
  unfold jointMild7Weight jointMild7Q
  simp only [if_pos,if_neg (by decide : 11≠7),if_neg (by decide : 13≠7),
    if_neg (by decide : 17≠7),if_neg (by decide : 19≠7)]
  unfold jointMildQ at *
  rw [Nat.one_mul] at h₄
  have hh := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul h₃ (Nat.mul_le_mul h₄ h₅))
  exact le_trans (le_of_eq (by ring)) (le_trans hh (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild7_exact
