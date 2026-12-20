import A211384Track22OriginSlope

/-!
# The exact price forces a large jump at the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem price_cancel {P V U D R X : Nat}
    (ha : j*(U*((U-k)*(V*y)+P*y*D))<(j+1)*(P*V*(y+1)*(U-k)))
    (hb : P*V*y≤R*D*X) (hr : 0<R*X) :
    j*U*P^2*y^2+j*U*y*((U-k)*R*X)<(j+1)*P*(y+1)*((U-k)*R*X) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=V)
  have hh := Nat.mul_lt_mul_of_pos_right ha hr
  have ht := Nat.mul_le_mul_left (j*U*P*y) hb
  rw [show (j*U*P^2*y^2+j*U*y*((U-k)*R*X))*V =
    j*U*P*y*(P*V*y)+j*U*y*((U-k)*R*X)*V by grind]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_right ht _) ?_
  rw [Nat.mul_add U, Nat.mul_add j,Nat.add_mul] at hh
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le hh (Nat.le_of_eq (by ac_rfl)))

theorem price_combine {P U W : Nat} (hy : 20≤y) (hj : 2≤j)
    (hu : P*y≤U*(y+2)) (hp : 0<U)
    (ha : j*U*P^2*y^2+j*U*y*W<(j+1)*P*(y+1)*W) :
    j*U^2*y*(y+2)<(y+1+3*j)*W := by
  have hs := Nat.mul_le_mul_right W (price_tangent hy hj hu)
  have hh := Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos hp
    (Nat.pow_pos (by omega : 0<y+2) (n:=2)))
  rw [Nat.add_mul, Nat.mul_right_comm ((j+1)*P*(y+1)),←Nat.mul_assoc ((j+1)*P*(y+1)) U] at hh
  rw [Nat.add_mul (j*U^2*(y+2)^2*y)] at hs
  have ht := Nat.lt_of_lt_of_le hh hs
  rw [show j*U*y*W*(U*(y+2)^2) = j*U^2*(y+2)^2*y*W by grind, Nat.add_comm (j*U^2*(y+2)^2*y*W)] at ht
  have hv := Nat.lt_of_add_lt_add_right ht
  apply Nat.lt_of_mul_lt_mul_right (a:=P^2*y*(y+2))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by grind))
    (Nat.lt_of_lt_of_le hv (Nat.le_of_eq (by ac_rfl)))

theorem price_bound {P V U D R X : Nat} (hy : 20≤y) (hj : 2≤j)
    (hu : P*y≤U*(y+2)) (hp : 0<U) (hk : 2*k≤U)
    (ha : j*(U*((U-k)*(V*y)+P*y*D))<(j+1)*(P*V*(y+1)*(U-k)))
    (hb : P*V*y≤R*D*X) (hr : 0<R*X) :
    4*j*k*y*(y+2)<(y+1+3*j)*R*X := by
  have ht := price_combine hy hj hu hp (price_cancel ha hb hr)
  apply Nat.lt_of_mul_lt_mul_right (a:=U-k)
  rw [show 4*j*k*y*(y+2)*(U-k) = j*(4*k*(U-k))*y*(y+2) by ac_rfl]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (price_square hk))))
    (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.price_cancel
#print axioms A211384Rounding.price_combine
#print axioms A211384Rounding.price_bound
