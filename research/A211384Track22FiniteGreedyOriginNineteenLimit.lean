import A211384Track22FiniteGreedyOriginSeventeenChain

/-!
# Three simultaneous short deletions paid by two interlaced chains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_nineteen_pay {P N X Y B : Nat}
    (h₁ : P^15*B^9≤N^9*Y^15) (h₂ : N*X<P^2) (h₃ : Y^3<36*X) (hy : 0<Y) :
    B^3*Y^4<36^3*P := by
  have h₄ : B^9*X^9<P^3*Y^15 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P^15)
    calc
      _ = P^15*B^9*X^9 := by ac_rfl
      _ ≤ N^9*Y^15*X^9 := Nat.mul_le_mul_right _ h₁
      _ = (N*X)^9*Y^15 := by ring
      _ < (P^2)^9*Y^15 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h₂ (by decide))
        (Nat.pow_pos hy)
      _ = _ := by ring
  apply (Nat.pow_lt_pow_iff_left (by decide : (3:Nat)≠0)).mp
  apply Nat.lt_of_mul_lt_mul_right (a:=Y^15)
  calc
    (B^3*Y^4)^3*Y^15 = B^9*(Y^3)^9 := by ring
    _ ≤ B^9*(36*X)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃.le _)
    _ = 36^9*(B^9*X^9) := by ring
    _ < 36^9*(P^3*Y^15) := Nat.mul_lt_mul_of_pos_left h₄ (by decide)
    _ = _ := by ring

theorem origin_nineteen_calc {P N Y B C D F G H I J : Nat}
    (h₁ : D*H≤N*C) (h₂ : I*G≤N*B) (h₃ : B*F≤G*Y) (h₄ : B*C≤D*Y)
    (h₅ : P^2≤J*I) (h₆ : P*J≤H*I) (h₇ : I^2≤F*Y)
    (hb : 0<B) (hc : B≤C) (hd : D≤I) :
    P^15*B^9≤N^9*Y^15 := by
  have h₈ : B*H≤N*Y := by
    apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le hb hc)
    calc
      _ = B*C*H := by ac_rfl
      _ ≤ D*Y*H := Nat.mul_le_mul_right _ h₄
      _ = D*H*Y := by ac_rfl
      _ ≤ N*C*Y := Nat.mul_le_mul_right _ h₁
      _ = _ := by ac_rfl
  have h₉ : I^3≤N*Y^2 := by
    apply Nat.le_of_mul_le_mul_right _ hb
    calc
      _ = I*B*I^2 := by ring
      _ ≤ I*B*(F*Y) := Nat.mul_le_mul_left _ h₇
      _ = I*(B*F)*Y := by ac_rfl
      _ ≤ I*(G*Y)*Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃)
      _ = I*G*Y^2 := by ring
      _ ≤ N*B*Y^2 := Nat.mul_le_mul_right _ h₂
      _ = _ := by ac_rfl
  have h₁₀ : P^3*B≤N*Y*I^2 := by
    calc
      _ = P*P^2*B := by ring
      _ ≤ P*(J*I)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₅)
      _ = P*J*I*B := by ac_rfl
      _ ≤ H*I*I*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₆)
      _ = B*H*I^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h₈
  have h₁₁ : B^2≤I*Y := by
    rw [Nat.pow_two]
    exact le_trans (Nat.mul_le_mul_left _ hc) (le_trans h₄ (Nat.mul_le_mul_right _ hd))
  calc
    _ = (P^3*B)^5*(B^2)^2 := by ring
    _ ≤ (N*Y*I^2)^5*(I*Y)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left h₁₀ _)
      (Nat.pow_le_pow_left h₁₁ _)
    _ = N^5*Y^7*(I^3)^4 := by ring
    _ ≤ N^5*Y^7*(N*Y^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₉ _)
    _ = _ := by ring

end A211384Rounding
#print axioms A211384Rounding.origin_nineteen_pay
#print axioms A211384Rounding.origin_nineteen_calc
