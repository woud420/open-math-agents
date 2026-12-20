import A211384Track22OriginShift

/-!
# The exact scaled price for both orientations
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.row_scaled (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    (a (z-1)*previousRow p q z)*(a (z-1)^2-3)≤
      (a (z-1)*a (p*z-1))*(a (z-1)*a (q*z-1)) := by
  have ht := Nat.mul_le_mul_right (a (z-1)^2) (h.row_fraction hz hs hf hh)
  have hu := Nat.mul_le_mul_right (a (z-1)) (show
    Q p (z-1)*Q q (z-1)*a (z-1)≤previousRow p q z from Nat.le_add_right ..)
  rw [Nat.mul_assoc (Q p (z-1)*_),←Nat.pow_two] at hu
  rw [Nat.add_mul,Nat.mul_assoc 3] at ht
  rw [Nat.mul_sub,Nat.mul_comm (a (z-1)) (previousRow ..),Nat.mul_comm _ 3,
    Nat.mul_mul_mul_comm,←Nat.pow_two,Nat.mul_comm (a (z-1)^2)]
  omega

theorem price_shift_bound {A B U D R X L : Nat} (hp : 0<A) (hy : 20≤y)
    (hj : 2≤j) (hu : A<U*(y+2)) (hk : 2*k≤U)
    (hl : (y*L)*(y^2-3)≤(y*A)*(y*B))
    (ha : j*(U*((U-k)*B+A*D))<(j+1)*(L*(U-k))) (hb : L≤R*D*X) :
    4*j*k*y*(y+2)^2 < (y*(y+2)+(2*y+3)*j)*R*X := by
  have hw : 0<y := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left ha hw
  rw [show y*(j*(U*((U-k)*B+A*D)))=j*(U*((U-k)*(y*B)+y*A*D)) by grind,
    show y*((j+1)*(L*(U-k)))=(j+1)*(y*L*(U-k)) by ac_rfl] at h₁
  have h₂ := price_sharp_cancel hl (Nat.mul_pos hw hp) h₁ (Nat.le_trans
    (Nat.mul_le_mul_left y hb) (Nat.le_of_eq (by ac_rfl : y*(R*D*X)=R*D*(y*X))))
  have ht : 20*y≤y^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ hy
  have he : y^2-3+(2*y+3)=y*(y+2) := by rw [Nat.mul_add,Nat.mul_comm y 2,←Nat.pow_two];omega
  have hm : y*A≤U*(y^2-3+(2*y+3)) := by
    rw [he,Nat.mul_left_comm U]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hu)
  have h₃ := price_shift_combine (by omega) hj hm (by
    exact Nat.pos_of_mul_pos_right (Nat.lt_trans hp hu)) (by omega) h₂
  rw [he,Nat.mul_pow] at h₃
  apply Nat.lt_of_mul_lt_mul_right (a:=(U-k)*y)
  rw [show 4*j*k*y*(y+2)^2*((U-k)*y) = j*(4*k*(U-k))*(y^2*(y+2)^2) by
    rw [Nat.pow_two y];ac_rfl]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (price_square hk)))
    (Nat.lt_of_lt_of_le h₃ (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Peak.row_scaled
#print axioms A211384Rounding.price_shift_bound
