import A211384Track22FiniteJointLossMild11Upper

/-!
# Paying for the first two projected rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild11_pay {A Y W R V K : Nat} (ha : 0<A)
    (hc : 17^5*(A*V)≤R*Y^5*W) (hh : Y≤2*K)
    (hd : K*Y*(R*W)<42*V) (he : Y^3≤2*A) : False := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hd ha
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<4)
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul he hh) (le_refl (Y*(R*W)))
  apply Nat.not_lt_of_ge hc
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) (le_trans h₃ (le_of_eq (by ring))))
    (lt_of_lt_of_le h₂ (le_trans (le_of_eq (show _=168*(A*V) by ring))
      (Nat.mul_le_mul_right _ (by decide))))

theorem joint_mild11_keep {A Y W V K : Nat} (ha : 0<A)
    (hc : 17^5*(A*V)≤Y*Y^5*W) (hh : Y≤2*K)
    (hd : K*Y*(A*W)<42*V) (he : Y^2≤A) : False := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hd ha
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<2)
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul he hh) (Nat.mul_le_mul he (le_refl (Y*W)))
  apply Nat.not_lt_of_ge hc
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) (le_trans h₃ (le_of_eq (by ring))))
    (lt_of_lt_of_le h₂ (le_trans (le_of_eq (show _=84*(A*V) by ring))
      (Nat.mul_le_mul_right _ (by decide))))

end A211384Rounding
#print axioms A211384Rounding.joint_mild11_pay
#print axioms A211384Rounding.joint_mild11_keep
