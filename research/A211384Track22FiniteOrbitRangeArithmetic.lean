import A211384Track22FiniteOrbitRangeBridge

/-!
# Retaining both jumps when the two upper terms are also large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_range_arithmetic {P X Y U V J D B : Nat}
    (ha : 0<Y)
    (h₀ : Y*X*(U*V)*D<4*P*(B^2*J)) (h₁ : Y*J≤7*P*Y^2)
    (h₂ : X^i*P≤Y^i*U) (h₃ : X^i*P≤Y^i*V) :
    X^(2*i+1)*D<28*B^2*Y^(2*i) := by
  have h₄ := Nat.mul_le_mul h₂ h₃
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (Y^i),←Nat.pow_add,←Nat.pow_add,
    ←Nat.two_mul] at h₄
  have ht := Nat.mul_lt_mul_of_pos_left h₀ (Nat.mul_pos ha (Nat.pow_pos (n:=2*i) ha))
  have hu := Nat.mul_le_mul_right (4*P*B^2*Y^(2*i)) h₁
  have hv := Nat.mul_le_mul_right (Y^2*X*D) h₄
  apply Nat.lt_of_mul_lt_mul_left (a:=P^2*Y^2)
  rw [Nat.pow_succ X]
  nlinarith only [ht,hu,hv]

end A211384Rounding
#print axioms A211384Rounding.orbit_range_arithmetic
