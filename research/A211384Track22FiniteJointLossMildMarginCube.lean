import A211384Track22FiniteJointLossMildMarginPaid

/-!
# Three quantitative bounds for a single large prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_margin_cube {K X T Y : Nat} (hy : 0<Y) (hx : Y^2<X)
    (hm : (64*(K*X))^3*T≤Y^10) : 262144*K^3*T≤Y^4 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=6) hy)
  have hi := Nat.mul_le_mul_right T (Nat.pow_le_pow_left (Nat.mul_le_mul_left (64*K) hx.le) 3)
  rw [Nat.mul_assoc 64 K X] at hi
  exact le_trans (le_of_eq (by ring)) (le_trans hi (le_trans hm (le_of_eq (by ring))))

theorem joint_margin_blocks {K T Y : Nat} (hy : 0<Y) (hk : Y≤2*K)
    (hm : 262144*K^3*T≤Y^4) :
    32768*T≤Y ∧ 131072*K^2*T≤Y^3 ∧ 2147483648*K*T^2≤Y^3 := by
  have h₁ : 131072*K^2*T≤Y^3 := by
    apply Nat.le_of_mul_le_mul_right _ hy
    exact le_trans (Nat.mul_le_mul_left _ hk) (le_trans (le_of_eq (by ring))
      (le_trans hm (le_of_eq (by ring))))
  have h₂ : 65536*K*T≤Y^2 := by
    apply Nat.le_of_mul_le_mul_right _ hy
    exact le_trans (Nat.mul_le_mul_left _ hk) (le_trans (le_of_eq (by ring))
      (le_trans h₁ (le_of_eq (by ring))))
  have h₃ : 32768*T≤Y := by
    apply Nat.le_of_mul_le_mul_right _ hy
    exact le_trans (Nat.mul_le_mul_left _ hk) (le_trans (le_of_eq (by ring))
      (le_trans h₂ (le_of_eq (by ring))))
  exact ⟨h₃,h₁,le_trans (le_of_eq (by ring))
    (le_trans (Nat.mul_le_mul h₂ h₃) (le_of_eq (by ring)))⟩

end A211384Rounding
#print axioms A211384Rounding.joint_margin_blocks
