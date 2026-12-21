import A211384Track22FiniteJointLossOrbitFullTop

/-!
# Four comparisons bound all six quotient factors at once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_direct_five (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : r∣x) (hs : s∣x) (ht : t∣x) (hu : u∣x) (hv : v∣x) (hw : w∣x)
    (hi : 7≤r) (hj : 11≤s) (hk : 11≤t) (hl : 11≤u)
    (ho : ¬2∣r) (ho' : ¬2∣u) (he : 5*r≤2*w) (he' : 5*s≤3*v) :
    (jointFiveQ x r*jointFiveQ x s*jointFiveQ x t*jointFiveQ x u*
      jointFiveQ x v*jointFiveQ x w*a (2*x))^2≤a (5*x-1)^7 := by
  have h₁ := h.joint_full_top_five hx hn hr hw ho he
  have h₂ := h.joint_full_middle_five hx hn hr hs hv hi hj he'
  have h₃ := h.joint_full_bottom_five hx hn hs hu hj hl ho'
  have h₄ := h.joint_full_square_five hx hn ht hk
  have h₅ := Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
  have h₆ : jointFiveQ x r*jointFiveQ x s*jointFiveQ x u*jointFiveQ x v*
      jointFiveQ x w*a (2*x)≤a (5*x-1)^3 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
      (positive (Nat.zero_lt_of_lt (joint_full_at hx hr).1))
      (positive (Nat.zero_lt_of_lt (joint_full_at hx hs).1)))
    apply le_trans _ (le_trans h₅ (le_of_eq (by ring)))
    exact le_trans (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (positive (Nat.zero_lt_of_lt (joint_full_at hx hw).1))
        (positive (Nat.zero_lt_of_lt (joint_full_at hx hv).1)))) (le_of_eq (by ring))
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left h₆ 2) h₄) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_direct_five
