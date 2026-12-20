import A211384Track22OriginSharp

/-!
# The preceding row pays for both lower bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem price_sharp_cancel {A B U D R X L : Nat} (hl : L*y≤A*B) (hp : 0<A)
    (ha : j*(U*((U-k)*B+A*D))<(j+1)*(L*(U-k)))
    (hb : L≤R*D*X) :
    j*U*A^2+j*U*y*((U-k)*R*X)<(j+1)*A*((U-k)*R*X) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=D)
  have ht := Nat.mul_lt_mul_of_pos_right ha hp
  have he : j*U*A^2*D+j*U*y*((U-k)*L)<(j+1)*A*((U-k)*L) := by
    rw [show j*(U*((U-k)*B+A*D))*A=j*U*A^2*D+j*U*(U-k)*(A*B) by grind,
      show (j+1)*(L*(U-k))*A=(j+1)*A*((U-k)*L) by ac_rfl] at ht
    refine Nat.lt_of_le_of_lt (Nat.add_le_add_left ?_ _) ht
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ hl)
  have hv : j*U*y<(j+1)*A := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (Nat.le_add_left ..) he)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hb
  have hh := Nat.add_lt_add_of_lt_of_le he (Nat.mul_le_mul_right ((U-k)*b) (Nat.le_of_lt hv))
  rw [show (j*U*A^2+j*U*y*((U-k)*R*X))*D =
    j*U*A^2*D+j*U*y*((U-k)*(R*D*X)) by grind,
    show (j+1)*A*((U-k)*R*X)*D=(j+1)*A*((U-k)*(R*D*X)) by ac_rfl,
    hb,Nat.mul_add (U-k),Nat.mul_add (j*U*y),Nat.mul_add ((j+1)*A),←Nat.add_assoc]
  exact hh

end A211384Rounding
#print axioms A211384Rounding.price_sharp_cancel
