import A211384Track22FiniteJointLossMildResetPaid

/-!
# Combining a single reset product with two pair inequalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_reset_pay {A B C D E G H I J K L M V W Y U : Nat}
    (hu : 0<U) (hv : 1296≤V)
    (he : Y^2*U≤A*B*C*D*E*G)
    (h₁ : E*A≤Y*H) (h₂ : G*G≤Y*K) (h₃ : B≤I) (h₄ : C≤J) (h₅ : D≤L)
    (h₆ : M≤Y) (h₇ : W≤Y) (h₈ : V≤U) :
    1296*(M*W*G)≤Y^2*(I*J*K*L*H) := by
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂)
    (Nat.mul_le_mul (Nat.mul_le_mul h₃ h₄) h₅)
  have hh := Nat.mul_le_mul_right G he
  have hp := Nat.mul_le_mul_right G (Nat.mul_le_mul_right U (Nat.mul_le_mul h₆ h₇))
  rw [←Nat.pow_two] at hp
  have he' : U*(M*W*G)≤A*B*C*D*E*G*G := by
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans hp hh)
  apply Nat.le_of_mul_le_mul_left _ hu
  exact le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul_left 1296 he')
    (le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul (le_trans hv h₈) h₀)
      (le_of_eq (by ring)))))

end A211384Rounding
#print axioms A211384Rounding.joint_reset_pay
