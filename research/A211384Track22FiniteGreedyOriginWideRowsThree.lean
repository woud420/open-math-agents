import A211384Track22FiniteGreedyOriginWideRowsBound

/-!
# Three simultaneous multiplier gains under a common cost bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_row_three {P X Y U V W D E F M C : Nat}
    (hp : 0<P) (ha : 0<Y) (hc : 0<C)
    (h₀ : Y*M*X<4*P^2) (h₁ : U*V*W≤M*(D*E*F))
    (h₂ : X^i*P≤Y^i*U) (h₃ : X^i*P≤Y^i*V) (h₄ : X^i*P≤Y^i*W)
    (h₅ : D*E*F≤P*Y^2*C^3) :
    X^(3*i+1)<4*C^3*Y^(3*i+1) := by
  have hh : X^(3*i)*P^3≤Y^(3*i)*(U*V*W) := by
    rw [show 3*i=i+i+i by omega,Nat.pow_add,Nat.pow_add,Nat.pow_add Y,Nat.pow_add Y]
    exact le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul (Nat.mul_le_mul h₂ h₃) h₄)
      (le_of_eq (by ac_rfl)))
  have h₆ := le_trans hh (Nat.mul_le_mul_left _ (le_trans h₁ (Nat.mul_le_mul_left _ h₅)))
  have h₇ := Nat.mul_lt_mul_of_pos_right h₀
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (n:=3*i+1) ha) hp) (Nat.pow_pos (n:=3) hc))
  apply Nat.lt_of_mul_lt_mul_right (a:=P^3)
  rw [Nat.pow_succ X,Nat.pow_succ Y]
  rw [Nat.pow_succ Y] at h₇
  exact lt_of_eq_of_lt (by ac_rfl) (lt_of_le_of_lt (Nat.mul_le_mul_right X h₆)
    (lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq h₇ (by ring))))

theorem origin_row_cost_mul {D E F C A B G R : Nat} (hd : D≤A*C) (he : E≤B*C) (hf : F≤G*C)
    (hh : A*B*G≤R) :
    D*E*F≤R*C^3 := by
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hd he) hf)
    (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hh))

end A211384Rounding
#print axioms A211384Rounding.origin_row_three
#print axioms A211384Rounding.origin_row_cost_mul
