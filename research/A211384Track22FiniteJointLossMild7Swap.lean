import A211384Track22FiniteJointLossMild7Near

/-!
# Swapping the two projected columns for the exceptional factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_mild7_swap (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointMild7Index x i) (hj : JointMild7Index x j) (hl : 17≤j) (hp : IsPrime j)
    (hv : i=7 ∨ i=13 ∧ 23≤j) :
    17^2*(jointMild7Weight x i*jointMild7Weight x j)≤a (5*x-1)^2 := by
  unfold jointMild7Weight jointMild7Q
  rw [if_neg (by omega : j≠7),Nat.pow_two 17,Nat.pow_two]
  have := joint_orbit_primes hp (by omega)
  rcases hv with rfl|⟨rfl,hh⟩
  · rw [if_pos rfl]
    have h₁ := h.joint_mild7_shift hx hn hi hj (by decide : 0<2) (by decide : 0<2)
      (by decide : 0<3) (by decide) (by omega)
    have h₂ := h.joint_mild7_shift hx hn hj hi (by decide : 0<7) (by decide : 0<1)
      (by omega : 0<(j-1)/7) (by omega) (by omega)
    unfold jointMildQ at *
    rw [Nat.one_mul] at h₂
    exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul h₁ h₂)
  rw [if_neg (by decide : 13≠7)]
  have h₁ := h.joint_mild7_shift hx hn hi hj (by decide : 0<7) (by decide : 0<2)
    (by decide : 0<1) (by decide) (by omega)
  have h₂ := h.joint_mild7_shift hx hn hj hi (by decide : 0<7) (by decide : 0<2)
    (by omega : 0<(j-1)/7) (by omega) (by omega)
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild7_swap
