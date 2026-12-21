import A211384Track22FiniteJointLossOrbitLine

/-!
# The bound when the least prime is seven and the largest is at least thirty-seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_hept_far (h : Prior n) (hc : ¬Nat.Prime z) (hn : z≤n)
    (o : JointHeptLine z r s t u v w) (hl : 37≤w) :
    jointHept z 7*jointHept z r*jointHept z s*jointHept z t*jointHept z u*
      jointHept z v*jointHept z w≤a (z-1)^7 := by
  obtain ⟨hr,hs,ht,hu,hv,hw,ha,hb,hc'⟩ := o.lower
  have h₄ := o.h₄
  have h₅ := o.h₅
  have h₆ := o.h₆
  have c₁ := h.joint_hept_single hc hn o.f₃ (by omega)
  have c₂ := h.joint_hept_single hc hn o.f₄ (by omega)
  have c₃ := h.joint_hept_single hc hn o.f₅ (by omega)
  have c₄ := h.joint_hept_single hc hn o.f₆ (by omega)
  have c₅ := h.joint_hept_outer hc hn o.f₀ o.f₆ rfl (by omega)
  have c₆ := h.joint_hept_two_more hc hn o.f₂ o.f₃ hs ht
  by_cases hh : 31≤v
  · have c₇ := h.joint_hept_adj hc hn o.f₁ o.f₅ (by omega) hh
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₆) c₇) c₂) (le_of_eq (by ring)))
  rcases hr with hr|hr
  · by_cases he : v=23
    · have c₇ := h.joint_hept_supplement hc hn o.f₁ o.f₅ (by omega) (by omega) (by omega)
        (by omega) (by omega)
      exact le_trans (le_of_eq (by ac_rfl)) (le_trans
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₆) c₇) c₂) (le_of_eq (by ring)))
    by_cases hu' : u=19
    · have c₇ := h.joint_hept_middle_eleven hc hn o.f₁ o.f₂ o.f₅ hr (hb hu').2 (by omega)
      exact le_trans (le_of_eq (by ac_rfl)) (le_trans
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₇) c₁) c₂) (le_of_eq (by ring)))
    have c₇ := h.joint_hept_supplement hc hn o.f₁ o.f₄ (by omega) (by omega) (by omega)
      (by omega) (by omega)
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₆) c₇) c₃) (le_of_eq (by ring)))
  have c₇ := h.joint_hept_two_more hc hn o.f₁ o.f₄ hr (by omega)
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₆) c₇) c₃) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_hept_far
