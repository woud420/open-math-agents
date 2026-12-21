import A211384Track22FiniteJointLossMildMarginLow

/-!
# Combining the two large deletions with the top half
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_margin_charge {A D K Y T V : Nat}
    (h₁ : K*Y^2*V<52488*D) (h₂ : A≤K^3*Y)
    (h₃ : K*Y^2≤6*V) (h₄ : 2147483648*K*T^2≤Y^3) :
    A*T^2<D := by
  apply Nat.lt_of_mul_lt_mul_left _ (a:=6*52488)
  have hg := Nat.mul_le_mul_left (K^2*Y)
    (le_trans (Nat.mul_le_mul_right (K*T^2) (by decide : 6*52488≤2147483648))
      (le_trans (le_of_eq (by ac_rfl)) h₄))
  have hf := Nat.mul_le_mul_left (K*Y^2) h₃
  have h₅ := Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<6)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂))
    (lt_of_le_of_lt (le_trans (le_of_eq (by ring)) hg)
    (lt_of_le_of_lt (le_trans (le_of_eq (by ring)) hf)
    (lt_of_le_of_lt (le_of_eq (by ring)) (lt_of_lt_of_le h₅ (le_of_eq (by ring))))))

theorem joint_margin_cut {A D K Y T V X : Nat}
    (h₁ : K*Y^2*V<52488*D) (h₂ : A≤K^3*Y)
    (hy : 0<X) (h₃ : Y^2≤X) (h₄ : 131072*K^2*T≤Y^3) :
    A*V*T<D*X := by
  apply Nat.lt_of_mul_lt_mul_left _ (a:=52488)
  have hg := Nat.mul_le_mul_left (K*Y*V)
    (le_trans (Nat.mul_le_mul_right (K^2*T) (by decide : 52488≤131072))
      (le_trans (le_of_eq (by ac_rfl)) h₄))
  have hf := Nat.mul_le_mul_left (K*Y^2*V) h₃
  have h₅ := Nat.mul_lt_mul_of_pos_right h₁ hy
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)))
    (lt_of_le_of_lt (le_trans (le_of_eq (by ring)) hg)
    (lt_of_le_of_lt (le_trans (le_of_eq (by ring)) hf)
    (lt_of_lt_of_le h₅ (le_of_eq (by ring)))))

end A211384Rounding
#print axioms A211384Rounding.joint_margin_charge
#print axioms A211384Rounding.joint_margin_cut
