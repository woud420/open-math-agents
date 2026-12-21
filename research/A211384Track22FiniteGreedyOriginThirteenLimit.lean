import A211384Track22FiniteGreedyOriginOddShort

/-!
# Paying the deletion of eleven at the repeated prime thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_thirteen_cost {P N Y B C D E F T : Nat}
    (h₁ : P^2≤E*T) (h₂ : T^2≤D*Y) (h₃ : P^2≤F*C)
    (h₄ : B*D≤E*Y) (h₅ : C*E≤N*Y) (h₆ : B*F≤N*Y)
    (hb : B≤C) (hc : 0<C) :
    P^6*B^4≤N^4*Y^6 := by
  have h₇ : P^4*B≤E^3*Y^2 := by
    calc
      P^4*B = (P^2)^2*B := by ring
      _ ≤ (E*T)^2*B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ 2)
      _ = E^2*B*T^2 := by ring
      _ ≤ E^2*B*(D*Y) := Nat.mul_le_mul_left _ h₂
      _ = E^2*Y*(B*D) := by ring
      _ ≤ E^2*Y*(E*Y) := Nat.mul_le_mul_left _ h₄
      _ = E^3*Y^2 := by ring
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    P^6*B^4*C = (P^4*B)*(P^2)*(B^2*B*C) := by ring
    _ ≤ E^3*Y^2*(F*C)*(C^2*B*C) := Nat.mul_le_mul (Nat.mul_le_mul h₇ h₃)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)))
    _ = (C*E)^3*(B*F)*(Y^2*C) := by ring
    _ ≤ (N*Y)^3*(N*Y)*(Y^2*C) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left h₅ 3) h₆)
    _ = _ := by ring

theorem origin_thirteen_pay {P N X Y B : Nat}
    (h₁ : P^6*B^4≤N^4*Y^6) (h₂ : N*X<P^2) (h₃ : X≤B) (h₄ : Y^3<36*X)
    (hy : 0<Y) :
    B*Y^6<36^3*P := by
  have h₅ : X^2*B^2<P*Y^3 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2:Nat)≠0)).mp
    apply Nat.lt_of_mul_lt_mul_left (a:=P^6)
    calc
      P^6*(X^2*B^2)^2 = P^6*B^4*X^4 := by ring
      _ ≤ N^4*Y^6*X^4 := Nat.mul_le_mul_right _ h₁
      _ = (N*X)^4*Y^6 := by ring
      _ < (P^2)^4*Y^6 := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_left h₂ (by decide)) (Nat.pow_pos hy)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_right (a:=Y^3)
  calc
    B*Y^6*Y^3 = B*(Y^3)^3 := by ring
    _ ≤ B*(36*X)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₄.le _)
    _ = 36^3*X^2*B*X := by ring
    _ ≤ 36^3*X^2*B*B := Nat.mul_le_mul_left _ h₃
    _ = 36^3*(X^2*B^2) := by ring
    _ < 36^3*(P*Y^3) := Nat.mul_lt_mul_of_pos_left h₅ (by decide)
    _ = _ := by ring

end A211384Rounding
#print axioms A211384Rounding.origin_thirteen_cost
#print axioms A211384Rounding.origin_thirteen_pay
