import A211384Track22TopBottom

/-!
# The side terms also pay for the number of available multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Crossing.side_slots (h : Crossing p q z) (hs : share p q z b)
    (hq : a (q*z)=modulus (q*z)) (hb : a (z-1)≤b) :
    (slots p q z+1)^2*a (p*z-1)<multiplier (p*q*z)*a (p*z) := by
  have hh := h.paired hs
  rw [←reset_quotient hq] at hh
  have ht : T p q z<G p q z := Nat.lt_of_le_of_lt
    (Nat.div_mul_le_self ..) (by have := h.gpos;omega : G p q z-1<G p q z)
  have hu := Nat.mul_le_mul_left (G p q z) hh
  rw [Nat.mul_left_comm (G ..) (_-_) _] at hu
  have hl := Nat.lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_left h.raw_product (by omega))
  have hp := h.hp
  have hv := h.hq
  have hz := h.hz
  have hc : 0<C p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [C,Nat.div_mul_cancel (pair_mod hp hv (by omega))]
    exact modulus_pos _
  have h₁ := (after_spec (u:=G p q z-1) hc).1
  have h₂ : G p q z-T p q z≤C p q z := by unfold afterGrid at h₁;unfold T;omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
    (by omega : 0<z))
  have hg := slots_square h₂ (Nat.lt_of_lt_of_le hm h.slots_ge)
  rw [show slots p q z*C p q z=T p q z by rfl,Nat.add_sub_of_le (by omega)] at hg
  rw [←top_multiplier hp hv hz] at hl
  have ha := Nat.mul_lt_mul_of_pos_left hl
    (Nat.pow_pos (by omega : 0<slots p q z+1) (n:=2))
  have he := Nat.mul_le_mul_right (multiplier (p*q*z)*((Q p z*Q q z*a z)*a (z-1))) hg
  apply Nat.lt_of_mul_lt_mul_left (a:=(G p q z)^2*(Q q z*b))
  rw [←quot p z]
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (Nat.lt_of_lt_of_le ha
    (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans he ?_)))
  · rw [Nat.pow_two (G ..)]
    ac_rfl
  · ac_rfl
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hb))) (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.Crossing.side_slots
