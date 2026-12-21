import A211384Track22FiniteGreedyOriginWideBridgeThree

/-!
# A multiplicative lower bound on earlier collisions from every upper gain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_bridge_product {P X Y U V J G : Nat}
    (ha : 0<Y)
    (h₀ : Y*X*(U*V)<4*P*(G*J)) (h₁ : J≤P*Y^2)
    (h₂ : X^i*P≤Y^i*U) (h₃ : X^j*P≤Y^j*V) :
    X^(i+j+1)<4*G*Y^(i+j+1) := by
  have h₄ := Nat.mul_le_mul h₂ h₃
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (Y^i),←Nat.pow_add,←Nat.pow_add] at h₄
  have h₅ := Nat.mul_lt_mul_of_pos_left
    (lt_of_lt_of_le h₀ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁))) (Nat.pow_pos
      (n:=i+j) ha)
  apply Nat.lt_of_mul_lt_mul_left (a:=Y*(P*P))
  rw [Nat.pow_succ X,Nat.pow_succ Y]
  exact lt_of_eq_of_lt (by ac_rfl)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (Y*X) h₄)
      (lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq h₅ (by ring))))

theorem Peak.origin_bridge_product (h : Peak p p (r*s*x))
    (hr : 1<r) (hs : 1<s) (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hp : p≤x) (hf : OriginTriangleFit p r s)
    (h₁ : a (r*s*x)^i*a (p*(r*s*x))≤a (r*s*x-1)^i*a (p*p*(s*x)))
    (h₂ : a (r*s*x)^j*a (p*(r*s*x))≤a (r*s*x-1)^j*a (p*p*(r*x))) :
    a (r*s*x)^(i+j+1)<4*originTriangle p r s x*a (r*s*x-1)^(i+j+1) := by
  have hz := h.base
  exact A211384Rounding.origin_bridge_product (positive (by omega))
    (h.origin_bridge_three hr hs hh) (h.origin_triangle_fit hp hf) h₁ h₂

end A211384Rounding
#print axioms A211384Rounding.origin_bridge_product
#print axioms A211384Rounding.Peak.origin_bridge_product
