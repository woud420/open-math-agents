import A211384Track22TopCharge

/-!
# Keeping the remainder in the comparison with the final multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem slots_square (hd : d≤c) (hl : 0<k) :
    (k+1)^2*(d*c)≤(k*c+d)^2 := by
  have h₁ := Nat.le_mul_of_pos_left c (Nat.mul_pos hl hl)
  have h₂ := Nat.mul_le_mul_right (c-d) (Nat.le_trans hd h₁)
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  rw [Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.add_mul (k*c),Nat.mul_add k,
    Nat.one_mul,Nat.mul_one,Nat.add_mul,Nat.add_mul,Nat.mul_add (k*c),
    Nat.mul_add d,Nat.succ_mul]
  rw [show k*c*(k*c)=k*k*c*c by ac_rfl, show d*(k*c)=k*(d*c) by ac_rfl,
    show k*c*d=k*(d*c) by ac_rfl,show k*k*(d*c)=k*k*c*d by ac_rfl]
  have := Nat.mul_le_mul_left (k*k*c) hd
  have := Nat.mul_le_mul_left d hd
  omega

theorem slots_cube (hd : d≤c) (hl : 0<k) :
    (k+1)^3*(d^2*c)≤(k*c+d)^3 := by
  have h₁ := Nat.mul_le_mul (slots_square hd hl)
    (by rw [Nat.succ_mul];exact Nat.add_le_add_right (Nat.mul_le_mul_left k hd) d :
      (k+1)*d≤k*c+d)
  rw [Nat.pow_succ,Nat.pow_succ (k*c+d),Nat.pow_two d]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h₁

theorem Crossing.sharp_slots (h : Crossing p q z) :
    (slots p q z+1)^3*((G p q z-T p q z)^2*C p q z)≤(G p q z)^3 := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hh := h.slots_ge
  have hi := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
    (by omega : 0<z))
  have hc : 0<C p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [C,Nat.div_mul_cancel (pair_mod hp hq (by omega))]
    exact modulus_pos _
  have hv := (after_spec (u:=G p q z-1) hc).1
  have ht : T p q z≤G p q z := Nat.le_trans (Nat.div_mul_le_self ..) (Nat.sub_le ..)
  have hb : G p q z-T p q z≤C p q z := by unfold afterGrid at hv;unfold T;omega
  have hs := slots_cube hb (by omega : 0<slots p q z)
  rwa [show slots p q z*C p q z=T p q z by rfl,Nat.add_sub_of_le ht] at hs

end A211384Rounding
#print axioms A211384Rounding.slots_square
#print axioms A211384Rounding.slots_cube
#print axioms A211384Rounding.Crossing.sharp_slots
