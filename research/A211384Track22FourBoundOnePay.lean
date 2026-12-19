import A211384Track22FourBoundOneExponent

/-!
# A square transfer below the multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem single_pack_size (hx : 10000≤x) (ht : y≤p*x) (hy : x≤y)
    (hs : 524288*(p*x)^5*x≤y^6) (hh : 6*5^i*x≤5*y) (hj : 4*3^j*y≤3*(p*x)) :
    2^(2*(i+1)+(j+1))*(p*x+1)≤p*y := by
  have hv : 1000≤p*x := by omega
  have he := single_exponent_price (by omega : 0<y) (single_five_cost hh)
    (single_three_cost hj) (single_exponent_aux (by omega) ht hs)
  rw [Nat.pow_add]
  generalize h : 2^(2*(i+1))*2^(j+1)=k at he ⊢
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<1000)
  apply Nat.le_trans (Nat.mul_left_comm _ _ _ ▸ Nat.mul_le_mul_left k
    (by omega : 1000*(p*x+1)≤1001*(p*x)))
  have hh' := Nat.mul_le_mul_left p he
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh' (Nat.le_of_eq (by ac_rfl)))

theorem single_product {D E F H : Nat} (hx : 0<x) (hy : 0<y) (ht : t=p*x) (hu : u=p*y)
    (ha : a y≤D*H^i*a x)
    (hb : a t≤E*H^j*a y)
    (hc : H^(2*i+j)*a t≤F*a u) :
    Q p x^2≤D^2*E*F*Q p y := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (positive hx) (n:=2))
    (positive hy))
  rw [←Nat.mul_assoc,←Nat.mul_pow,quot,←ht,Nat.mul_assoc _ (Q p y),
    Nat.mul_comm (a x ^ 2),←Nat.mul_assoc (Q p y),quot,←hu]
  have h₁ := Nat.mul_le_mul_right (a t*a y) hb
  have h₂ := Nat.mul_le_mul_left (E*H^j*a t) (Nat.pow_le_pow_left ha 2)
  have h₃ := Nat.mul_le_mul_left (D^2*E*a x^2) hc
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm i 2] at h₂
  rw [Nat.pow_add] at h₃
  rw [Nat.pow_two (a t)]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₁ _)
  apply Nat.le_trans (Nat.le_of_eq (by rw [Nat.pow_two (a y)];ac_rfl)) (Nat.le_trans h₂ _)
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₃ _)
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.single_pack_size
#print axioms A211384Rounding.single_product
