import A211384Track22SpanBlock

/-!
# Bounds independent of the prime sizes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.row_scale (h : Crossing p q z) (hl : q*(z-1)≤i) :
    (z-1)*previousRow p q z ≤ z*(Q p i*a i) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have ha := growth.scale (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) (z-1)
  rw [Nat.mul_comm (z-1) (p*q),Nat.mul_assoc p q] at ha
  have hx := Nat.le_trans ha (term_mono (Nat.mul_le_mul_left p hl))
  have ht := Nat.mul_le_mul_left (z-1) (h.row_le hl)
  rw [Nat.mul_add,Nat.sub_mul z 1 (Q p i*a i),Nat.one_mul] at ht
  rw [←quot p i] at hx
  have := Nat.le_mul_of_pos_left (Q p i*a i) (by omega : 0<z)
  omega

theorem Crossing.block_scale (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) :
    2*T p q z*((z-1)*Q p z)<G p q z*(z*Q p i) := by
  have hz := h.hz
  have ht := Nat.mul_lt_mul_of_pos_left (h.edge hb hs hf) (by omega : 0<z-1)
  rw [Nat.mul_left_comm (z-1) (G ..),
    show (z-1)*(T p q z*(Q p z*(2*a (q*z-1)))) =
      2*T p q z*((z-1)*Q p z)*a (q*z-1) by ac_rfl] at ht
  have hv := Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left _ (h.row_scale hl))
  rw [←Nat.mul_assoc z,←Nat.mul_assoc (G ..)] at hv
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (term_mono (by omega : i≤q*z-1))) hv)

theorem Crossing.block_strict (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) (hz : 4≤z) (hj : 2≤slots p q z) :
    Q p z<Q p i := by
  have hh := Nat.mul_le_mul_right (z-1) (h.step_slots hj)
  rw [Nat.mul_assoc,Nat.mul_assoc 3,Nat.mul_sub (G ..),Nat.mul_one,Nat.mul_sub (T ..),Nat.mul_one] at hh
  have he := Nat.mul_le_mul_left (G p q z) hz
  rw [Nat.mul_comm _ 4] at he
  have ht : G p q z*z≤2*T p q z*(z-1) := by
    rw [Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
    omega
  have hv := h.block_scale hb hs hf hl hu
  rw [←Nat.mul_assoc,←Nat.mul_assoc (G ..)] at hv
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) hv)

end A211384Rounding
#print axioms A211384Rounding.Crossing.row_scale
#print axioms A211384Rounding.Crossing.block_scale
#print axioms A211384Rounding.Crossing.block_strict
