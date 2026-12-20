import A211384Track22OriginCharge

/-!
# A tangent bound for the first rounded quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem price_slope (hy : 20≤y) (hj : 2≤j) :
    (j+1)*(y+1)*(y+2)≤2*j*y^2 := by
  have h₁ : 3*((y+1)*(y+2))≤4*y^2 := by
    have h₂ : 20*y≤y^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ hy
    have h₃ : 3*((y+1)*(y+2))=3*y^2+9*y+6 := by grind
    omega
  have ha := Nat.mul_le_mul_right ((y+1)*(y+2)) (by omega : 2*(j+1)≤3*j)
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm 3] at ha
  have hb := Nat.le_trans ha (Nat.mul_le_mul_left j h₁)
  rw [←Nat.mul_assoc (j+1),Nat.mul_left_comm j 4] at hb
  rw [Nat.mul_assoc 2]
  omega

theorem price_tangent {P U : Nat} (hy : 20≤y) (hj : 2≤j) (hu : P*y≤U*(y+2)) :
    (j+1)*P*(y+1)*U*(y+2)^2 ≤
      j*U^2*(y+2)^2*y+(y+1+3*j)*P^2*y*(y+2) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hu
  have ha := Nat.mul_le_mul_right (P*d) (price_slope hy hj)
  suffices he : j*U^2*(y+2)^2*y+(y+1+3*j)*P^2*y*(y+2)+
      (j+1)*(y+1)*(y+2)*(P*d) =
      (j+1)*P*(y+1)*U*(y+2)^2+2*j*y^2*(P*d)+j*y*d^2+4*j*P^2*y from by omega
  rw [Nat.mul_assoc j (U^2),←Nat.mul_pow U,show (j+1)*P*(y+1)*U*(y+2)^2 =
    (j+1)*P*(y+1)*(U*(y+2))*(y+2) by grind, hd]
  grind

theorem price_square {U : Nat} (hu : 2*k≤U) : 4*k*(U-k)≤U^2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hu
  have he : U^2=4*k*(U-k)+d^2 := by
    rw [hd,show 2*k+d-k=k+d by omega]
    grind
  omega

end A211384Rounding
#print axioms A211384Rounding.price_slope
#print axioms A211384Rounding.price_tangent
#print axioms A211384Rounding.price_square
