import A211384Track22FiniteJointLossMild7Point

/-!
# The two smaller middle primes use the extra term at one fifth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_mild7_near (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointMild7Index x i) (hj : JointMild7Index x j)
    (hl : 11≤ i) (ht : i≤13) (hk : 11≤j) :
    17*(jointMildQ 5 7 x i*jointMildQ 5 2 x j)*a x≤a (5*x-1)^2 := by
  have hi₁ := Nat.mul_div_cancel' hi.1
  have hj₁ := Nat.mul_div_cancel' hj.1
  have hi₂ := hi.2
  have hj₂ := hj.2
  have h₁ := Nat.mul_le_mul_right (x/i) hl
  have h₂ := Nat.mul_le_mul_right (x/i) ht
  have h₃ := Nat.mul_le_mul_right (x/j) hk
  have h₄ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<7*(x/i)) (.inr (by decide)) (by omega)
  have h₅ : a x*a (5*(2*(x/j)))≤a (5*x-1)*a (7*(x/i)) :=
    le_trans (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
      (le_trans h₄ (Nat.mul_le_mul_right _ (term_mono (by omega))))
  have h₆ := Nat.mul_le_mul_left (jointMildQ 5 7 x i) h₅
  have h₇ : jointMildQ 5 7 x i*a (7*(x/i))≤a (5*x-1) := by
    unfold jointMildQ
    rw [quot]
    exact term_mono (by omega)
  have h₈ : jointMildQ 5 7 x i*(a x*a (5*(2*(x/j))))≤a (5*x-1)^2 := by
    rw [Nat.pow_two]
    rw [Nat.mul_left_comm (jointMildQ 5 7 x i) (a (5*x-1))] at h₆
    exact le_trans h₆ (Nat.mul_le_mul_left _ h₇)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (joint_mild7_index_pos hj (by decide : 0<2))))
  rw [←quot 5 (2*(x/j))] at h₈
  unfold jointMildQ at *
  exact le_trans (le_of_eq (by ac_rfl)) h₈

theorem Prior.joint_mild7_center (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointMild7Index x i) (hl : 11≤ i) (ht : i≤13) :
    17*jointMild7Weight x i*a x≤a (5*x-1)^2 := by
  unfold jointMild7Weight jointMild7Q
  rw [if_neg (by omega),Nat.mul_comm (jointMildQ _ _ _ _)]
  exact h.joint_mild7_near hx hn hi hi hl ht hl

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild7_near
#print axioms A211384Rounding.Prior.joint_mild7_center
