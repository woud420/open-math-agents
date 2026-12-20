import A211384Track22FiniteSquareSlotUniform

/-!
# The cost of a rounded side above its first multiple

Keep the exact ratio of the gcd to the available top. Completing
a square gives a bound even when there is just one slot.
-/
namespace A211384Rounding

variable {j g k y W p q z A U : ℕ}

theorem exact_slot_cancel {A B U D R X L : Nat} (hl : L*y≤A*B) (hp : 0<A)
    (ha : j*(U*((U-k)*B+A*D))<g*(L*(U-k)))
    (hb : L≤R*D*X) :
    j*U*A^2+j*U*y*((U-k)*R*X)<g*A*((U-k)*R*X) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=D)
  have ht := Nat.mul_lt_mul_of_pos_right ha hp
  have he : j*U*A^2*D+j*U*y*((U-k)*L)<g*A*((U-k)*L) := by
    rw [show j*(U*((U-k)*B+A*D))*A=j*U*A^2*D+j*U*(U-k)*(A*B) by grind,
      show g*(L*(U-k))*A=g*A*((U-k)*L) by ac_rfl] at ht
    refine Nat.lt_of_le_of_lt (Nat.add_le_add_left ?_ _) ht
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ hl)
  have hv : j*U*y<g*A := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (Nat.le_add_left ..) he)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hb
  have hh := Nat.add_lt_add_of_lt_of_le he (Nat.mul_le_mul_right ((U-k)*b) (Nat.le_of_lt hv))
  rw [show (j*U*A^2+j*U*y*((U-k)*R*X))*D =
    j*U*A^2*D+j*U*y*((U-k)*(R*D*X)) by grind,
    show g*A*((U-k)*R*X)*D=g*A*((U-k)*(R*D*X)) by ac_rfl,
    hb,Nat.mul_add (U-k),Nat.mul_add (j*U*y),Nat.mul_add (g*A),←Nat.add_assoc]
  exact hh

theorem slot_square (hu : 0<U) (hj : 0<j)
    (ha : j*U*A^2+j*U*y*W<g*A*W) :
    4*j^2*U^2*y<g^2*W := by
  have hw : 0<W := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)
  apply Nat.lt_of_mul_lt_mul_right (a:=W)
  have ht := Nat.mul_lt_mul_of_pos_left ha (Nat.mul_pos (by decide : 0<4) (Nat.mul_pos hj hu))
  have hw : 2*(2*j*U*A)*(g*W)≤(2*j*U*A)^2+(g*W)^2 := by
    exact two_mul_le_add_sq _ _
  linarith

theorem slot_square_ratio {r x d h : ℕ} (hu : 2*k≤U) (hj : 0<j)
    (hk : 0<k) (hk' : k=g*d) (hr : r=d*h)
    (ha : j*U*A^2+j*U*y*((U-k)*r*x)<g*A*((U-k)*r*x)) :
    16*j^2*y<g*h*x := by
  have ht := slot_square (by omega : 0<U) hj ha
  have hs := Nat.mul_le_mul_right y (Nat.mul_le_mul_left (4*j^2) (price_square hu))
  have hh : g^2*((U-k)*r*x)=g*h*x*(k*(U-k)) := by rw [hk',hr];ring
  rw [hh] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=k*(U-k))
  linarith

end A211384Rounding
#print axioms A211384Rounding.slot_square_ratio
