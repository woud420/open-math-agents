import A211384Track22OriginFourthClose

/-!
# Bounding the preceding quotient by transferring the other fall
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem fourth_transfer {J P D V W X Y K R : Nat}
    (hy : 0<Y) (hp : 0<P) (hj : Y≤3*J) (hd : D*Y<6*V)
    (hb : P*V*Y≤W*D*X) (hs : J*W<m*K) (hx : X*R≤Y^4) :
    P*R<18*m*K*Y := by
  have ht : P*Y^2<6*W*X := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    calc
      _ = P*Y*(D*Y) := by rw [Nat.pow_two]; ac_rfl
      _ < P*Y*(6*V) := Nat.mul_lt_mul_of_pos_left hd (Nat.mul_pos hp hy)
      _ = 6*(P*V*Y) := by ac_rfl
      _ ≤ 6*(W*D*X) := Nat.mul_le_mul_left _ hb
      _ = _ := by ac_rfl
  have hw : P*Y^3<18*m*K*X := by
    have h6 : 0<6*W*X := Nat.zero_lt_of_lt ht
    calc
      _ = Y*(P*Y^2) := by rw [Nat.pow_succ]; ac_rfl
      _ < Y*(6*W*X) := Nat.mul_lt_mul_of_pos_left ht hy
      _ ≤ 3*J*(6*W*X) := Nat.mul_le_mul_right _ hj
      _ = 18*X*(J*W) := by rw [show 18=3*6 by decide]; ac_rfl
      _ < 18*X*(m*K) := Nat.mul_lt_mul_of_pos_left hs
        (Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_left h6))
      _ = _ := by ac_rfl
  by_cases hr : 0<R
  · apply Nat.lt_of_mul_lt_mul_right (a:=Y^3)
    calc
      _ = P*Y^3*R := by ac_rfl
      _ < 18*m*K*X*R := Nat.mul_lt_mul_of_pos_right hw hr
      _ = 18*m*K*(X*R) := by ac_rfl
      _ ≤ 18*m*K*Y^4 := Nat.mul_le_mul_left _ hx
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have hmk : 0<m*K := Nat.zero_lt_of_lt hs
  rw [show R=0 by omega,Nat.mul_zero,Nat.mul_assoc 18]
  exact Nat.mul_pos (Nat.mul_pos (by decide) hmk) hy

end A211384Rounding
#print axioms A211384Rounding.fourth_transfer
