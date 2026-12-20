import A211384Track22OriginPricePeak

/-!
# Bounding both sides using the actual preceding terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem price_sharp_tangent {A U : Nat} (hy : 20≤y) (hj : 2≤j) (hu : A≤U*(y+2)) :
    (j+1)*A*U*(y+2)^2 ≤
      j*U^2*(y+2)^2*y+(y+2+2*j)*A^2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hu
  have hx : (j+1)*(y+2)≤2*j*y := by
    have he := Nat.mul_le_mul_right y (by omega : 2≤j)
    have ht := Nat.mul_le_mul_left j hy
    rw [Nat.mul_comm j 20] at ht
    rw [Nat.mul_add,Nat.succ_mul,Nat.mul_comm _ 2,Nat.mul_assoc 2]
    omega
  have ha := Nat.mul_le_mul_right (A*d) hx
  suffices he : j*U^2*(y+2)^2*y+(y+2+2*j)*A^2+(j+1)*(y+2)*(A*d) =
      (j+1)*A*U*(y+2)^2+2*j*y*(A*d)+j*y*d^2 from by omega
  rw [Nat.mul_assoc j (U^2),←Nat.mul_pow U,show (j+1)*A*U*(y+2)^2 =
    (j+1)*A*(U*(y+2))*(y+2) by grind, hd]
  grind

theorem price_sharp_combine {A U W : Nat} (hy : 20≤y) (hj : 2≤j)
    (hu : A≤U*(y+2)) (hp : 0<U)
    (ha : j*U*A^2+j*U*y*W<(j+1)*A*W) :
    j*U^2*(y+2)^2<(y+2+2*j)*W := by
  have hs := Nat.mul_le_mul_right W (price_sharp_tangent hy hj hu)
  have hh := Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos hp
    (Nat.pow_pos (by omega : 0<y+2) (n:=2)))
  rw [Nat.add_mul, Nat.mul_right_comm ((j+1)*A),←Nat.mul_assoc ((j+1)*A) U] at hh
  rw [Nat.add_mul (j*U^2*(y+2)^2*y)] at hs
  have ht := Nat.lt_of_lt_of_le hh hs
  rw [show j*U*y*W*(U*(y+2)^2) = j*U^2*(y+2)^2*y*W by grind,
    Nat.add_comm (j*U^2*(y+2)^2*y*W)] at ht
  have hv := Nat.lt_of_add_lt_add_right ht
  apply Nat.lt_of_mul_lt_mul_right (a:=A^2)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by grind))
    (Nat.lt_of_lt_of_le hv (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.price_sharp_tangent
#print axioms A211384Rounding.price_sharp_combine
