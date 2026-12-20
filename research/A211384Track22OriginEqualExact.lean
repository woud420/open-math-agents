import A211384Track22OriginEqual
import A211384Track22OriginSpanLimit

/-!
# Keeping the loss ratio in the comparison of both previous quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.two_falls_exact (h : Crossing p q z)
    (hl : Q p z*k<b*Q p (z-1)) (hr : Q q z*m<c*Q q (z-1)) :
    Q p z*(k*m*a (z-1))<Q p (q*z)*(b*c*a z) := by
  have ht := Nat.mul_lt_mul_of_lt_of_lt hl hr
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm b] at ht
  have hh := Nat.mul_lt_mul_of_pos_right ht (positive (by have := h.hz;omega : 0<z-1))
  rw [Nat.mul_assoc,Nat.mul_assoc (b*c)] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=Q q z)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le hh (Nat.le_trans (Nat.mul_le_mul_left _ h.before_product)
      (Nat.le_of_eq (by ac_rfl))))

theorem Crossing.fall_bound (h : Crossing p q z)
    (hl : Q p z*u<Q p (q*z)*v) (hp : 0<u) :
    slots p q z*u<multiplier (p*q*z)*v := by
  have hc := origin_slots_upper h
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos
    (by have := h.hp;omega : 0<p) (by have := h.hq;omega : 0<q))
      (by have := h.hz;omega : 0<z))
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p (q*z))
  have hd := Nat.mul_lt_mul_of_pos_right hc hp
  rw [Nat.mul_assoc (multiplier ..)] at hd
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le (Nat.lt_trans hd (Nat.mul_lt_mul_of_pos_left hl hm))
      (Nat.le_of_eq (by ac_rfl)))

theorem Peak.equal_exact (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) :
    Q p z*a (z-1)^3<Q p (p*z)*(36*a z) := by
  have ht := h.equal_fall hz hs hf hh
  rw [Nat.pow_succ,Nat.pow_two]
  exact (h.crossing (by omega)).two_falls_exact ht ht

theorem Peak.equal_fourth (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) :
    a (z-1)^4<108*multiplier (p*p*z)*a z := by
  have hy := step_base_size (by omega : 26≤z)
  have ht := (h.crossing (by omega)).fall_bound (h.equal_exact hz hs hf hh)
    (Nat.pow_pos (by omega))
  rw [Nat.pow_succ']
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (by omega : a (z-1)≤3*slots p p z))
  rw [Nat.mul_assoc,show 108=3*36 by decide]
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left ht (by decide : 0<3)) (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Crossing.two_falls_exact
#print axioms A211384Rounding.Crossing.fall_bound
#print axioms A211384Rounding.Peak.equal_exact
#print axioms A211384Rounding.Peak.equal_fourth
