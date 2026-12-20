import A211384Track22OriginCharge

/-!
# A forced quotient decrease just before the jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem charge_drop_aux {P V A B : Nat} (ha : P*y≤A)
    (hb : V*y≤B)
    (ht : j*(A*(B+d*(y+2)))<(j+1)*(P*V*((y+1)*(y+2)))) :
    j*d*y<(y+1+3*j)*V := by
  have hu := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha
    (Nat.add_le_add_right hb (d*(y+2))))) ht
  have hv : j*(y*(V*y+d*(y+2)))<(j+1)*(V*((y+1)*(y+2))) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.lt_of_lt_of_le hu (Nat.le_of_eq (by ac_rfl)))
  have hw : j*(y*(V*y+d*(y+2)))+((y+1+3*j)*V)*(y+2)=
      (j+1)*(V*((y+1)*(y+2)))+j*d*y*(y+2)+4*(j*V) := by grind
  apply Nat.lt_of_mul_lt_mul_right (a:=y+2)
  omega

theorem ChargedArea.drop (hc : ChargedArea p q z) (hp : 1<p) (hq : 1<q)
    (hz : 1<z) :
    slots p q z*Q q z*a (z-1)<(a (z-1)+1+3*slots p q z)*Q q (z-1) :=
  charge_drop_aux (by rw [quot];exact term_mono (prev_index hp hz))
    (by rw [quot];exact term_mono (prev_index hq hz)) hc

theorem charge_drop_scale (hj : m≤j) (hh : j*d*y<(y+1+3*j)*v) :
    m*d*y<(y+1+3*m)*v := by
  by_cases hm : m=0
  · rw [hm,Nat.zero_mul,Nat.zero_mul]
    have hv := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hh)
    exact Nat.mul_pos (by omega) hv
  apply Nat.lt_of_mul_lt_mul_left (a:=j)
  have hi := Nat.mul_lt_mul_of_pos_left hh (by omega : 0<m)
  rw [show m*(j*d*y)=j*(m*d*y) by ac_rfl,←Nat.mul_assoc m, Nat.mul_add m,
    Nat.mul_left_comm m 3,Nat.mul_comm m j] at hi
  rw [←Nat.mul_assoc j (y+1+_),Nat.mul_add j, Nat.mul_left_comm j 3]
  exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hj) _))

end A211384Rounding
#print axioms A211384Rounding.charge_drop_aux
#print axioms A211384Rounding.ChargedArea.drop
#print axioms A211384Rounding.charge_drop_scale
