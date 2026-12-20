import A211384Track22OriginFraction

/-!
# Tangent bound with a variable shift
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem price_shift_tangent {A U : Nat} (hy : 3*c≤y) (hj : 2≤j) (hu : A≤U*(y+c)) :
    (j+1)*A*U*(y+c)^2 ≤
      j*U^2*(y+c)^2*y+(y+c+c*j)*A^2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hu
  have hx : (j+1)*(y+c)≤2*j*y := by
    have he := Nat.mul_le_mul_right y hj
    have ht := Nat.mul_le_mul_left j hy
    rw [Nat.mul_left_comm j 3] at ht
    rw [Nat.mul_add,Nat.succ_mul,Nat.succ_mul,Nat.mul_assoc 2]
    omega
  have ha := Nat.mul_le_mul_right (A*d) hx
  suffices he : j*U^2*(y+c)^2*y+(y+c+c*j)*A^2+(j+1)*(y+c)*(A*d) =
      (j+1)*A*U*(y+c)^2+2*j*y*(A*d)+j*y*d^2 from by omega
  rw [Nat.mul_assoc j (U^2),←Nat.mul_pow U,show (j+1)*A*U*(y+c)^2 =
    (j+1)*A*(U*(y+c))*(y+c) by grind, hd]
  grind

theorem price_shift_combine {A U W : Nat} (hy : 3*c≤y) (hj : 2≤j)
    (hu : A≤U*(y+c)) (hp : 0<U)
    (hb : 0<y+c) (ha : j*U*A^2+j*U*y*W<(j+1)*A*W) :
    j*U^2*(y+c)^2<(y+c+c*j)*W := by
  have hs := Nat.mul_le_mul_right W (price_shift_tangent hy hj hu)
  have hh := Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos hp
    (Nat.pow_pos hb (n:=2)))
  rw [Nat.add_mul, Nat.mul_right_comm ((j+1)*A),←Nat.mul_assoc ((j+1)*A) U] at hh
  rw [Nat.add_mul (j*U^2*(y+c)^2*y)] at hs
  have ht := Nat.lt_of_lt_of_le hh hs
  rw [show j*U*y*W*(U*(y+c)^2) = j*U^2*(y+c)^2*y*W by grind,
    Nat.add_comm (j*U^2*(y+c)^2*y*W)] at ht
  have hv := Nat.lt_of_add_lt_add_right ht
  apply Nat.lt_of_mul_lt_mul_right (a:=A^2)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by grind))
    (Nat.lt_of_lt_of_le hv (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.price_shift_tangent
#print axioms A211384Rounding.price_shift_combine
