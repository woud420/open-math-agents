import A211384Track22OriginCubic

/-!
# A quadratic jump when the slot count is large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_high_aux (hy : 8≤y) (hj : y<2*(j+1))
    (hh : j*(y/2)<v*(y/2+2*(j+1))) : y≤8*v := by
  have ht := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (by omega : y/2+2*(j+1)≤4*j))
  rw [←Nat.mul_assoc,Nat.mul_comm _ j] at ht
  have := Nat.lt_of_mul_lt_mul_left ht
  omega

theorem origin_high_loss (hm : 0<m) (hj : m≤j) (hy : 8≤y)
    (hh : y<2*(j+1)) (hc : y≤8*v)
    (ha : j*(2*v*(y+2))<m*x) (hl : m*u≤(j+1)*r) (hr : 0<r) :
    y^2<4*x ∧ u*y^2<5*r*x := by
  have he : y^2≤4*(2*v*(y+2)) := by
    rw [Nat.pow_two,←Nat.mul_assoc 4,←Nat.mul_assoc 4]
    exact Nat.mul_le_mul hc (by omega)
  have hf : j*y^2<4*(m*x) := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left j he)
    (by rw [Nat.mul_left_comm];exact Nat.mul_lt_mul_of_pos_left ha (by decide : 0<4))
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=m)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hj) (by rw [Nat.mul_left_comm m 4]; exact hf)
  have hb := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hf hr)
    (Nat.le_of_eq (by ac_rfl : 4*(m*x)*r=m*(4*r*x)))
  have hs : 4*(j+1)≤5*j := by omega
  have ht : 4*(m*u)≤5*j*r := Nat.le_trans (Nat.mul_le_mul_left 4 hl) (by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hs)
  have hw : 4*(m*u)*y^2<5*(m*(4*r*x)) := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (y^2) ht)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_lt_mul_of_pos_left hb (by decide : 0<5)))
  apply Nat.lt_of_mul_lt_mul_left (a:=4*m)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le hw (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.origin_high_aux
#print axioms A211384Rounding.origin_high_loss
