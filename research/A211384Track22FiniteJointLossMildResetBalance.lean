import A211384Track22FiniteJointLossMildResetFee

/-!
# A lower product from four consecutive shifts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_reset_balance {A B C D E F G H I J K L Y P R S T : Nat}
    (h₉ : 0<I*J*K*L*H)
    (hY : 0<Y)
    (he : A*(I*J*K*L*H)≤C*D*E*F*G*B)
    (ha : Y*R<6*A) (hb : Y*S<6*R)
    (hc : Y*T<6*S) (hd : Y*P<6*T)
    (h₁ : C≤Y) (h₂ : D≤Y) (h₃ : B≤P)
    (h₄ : 1296*(E*F*G)≤Y^2*(I*J*K*L*H)) : False := by
  have h₀ : Y^4*B<1296*A := by
    have h₅ := Nat.mul_lt_mul_of_pos_left hd hY
    rw [Nat.mul_left_comm Y 6] at h₅
    have h₆ := lt_trans h₅ (Nat.mul_lt_mul_of_pos_left hc (by decide : 0<6))
    have h₇ := Nat.mul_lt_mul_of_pos_left h₆ hY
    rw [Nat.mul_left_comm Y 6,Nat.mul_left_comm Y 6] at h₇
    have h₈ := lt_trans h₇ (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left hb (by decide : 0<6)) (by decide : 0<6))
    have h₉ := Nat.mul_lt_mul_of_pos_left h₈ hY
    rw [Nat.mul_left_comm Y 6,Nat.mul_left_comm Y 6,Nat.mul_left_comm Y 6] at h₉
    have h₁₀ := lt_trans h₉ (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left ha (by decide : 0<6)) (by decide : 0<6)) (by decide : 0<6))
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h₃)
      (lt_of_le_of_lt (le_of_eq (by ring)) (lt_of_lt_of_le h₁₀ (le_of_eq (by ring))))
  have h₅ := le_trans he (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)))))
  have h₆ := Nat.mul_le_mul_left 1296 h₅
  have h₇ := Nat.mul_le_mul_right B (Nat.mul_le_mul_left (Y*Y) h₄)
  have h₈ := le_trans h₆ (le_trans (le_of_eq (by ring)) h₇)
  exact Nat.not_lt_of_ge (le_trans (le_of_eq (by ring))
    (le_trans h₈ (le_of_eq (by ring)))) (Nat.mul_lt_mul_of_pos_right h₀ h₉)

end A211384Rounding
#print axioms A211384Rounding.joint_reset_balance
