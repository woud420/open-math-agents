import A211384Track22OriginScalePeak

/-!
# The product of two quotient decreases forces a cubic rise
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.before_product (h : Crossing p q z) :
    Q p (z-1)*Q q (z-1)*a (z-1) ≤ Q p (q*z)*Q q z*a z := by
  rw [Nat.mul_assoc (Q p (q*z)),quot,quot,←Nat.mul_assoc p q]
  exact Nat.le_trans (Nat.le_add_right ..) h.previous_bound

theorem Crossing.before_strict (h : Crossing p q z) :
    Q p (z-1)*Q q (z-1)*a (z-1) < Q p z*Q q z*a z := by
  have hq := h.hq
  have hz := h.hz
  exact Nat.lt_of_le_of_lt h.before_product (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right h.drop (q_pos (by omega) (by omega))) (positive (by omega)))

theorem Crossing.two_falls (h : Crossing p q z)
    (hl : Q p z*k<b*Q p (z-1)) (hr : Q q z*m<c*Q q (z-1)) :
    k*m*a (z-1)<b*c*a z := by
  have ht := Nat.mul_lt_mul_of_lt_of_lt hl hr
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm b] at ht
  have hh := Nat.mul_lt_mul_of_pos_right ht (positive
    (by have := h.hz;omega : 0<z-1))
  rw [Nat.mul_assoc,Nat.mul_assoc (b*c)] at hh
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p z*Q q z)
  exact Nat.lt_of_lt_of_le hh (Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_of_lt h.before_strict)) (Nat.le_of_eq (by ac_rfl)))

theorem Peak.equal_fall (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) :
    Q p z*a (z-1)<6*Q p (z-1) :=
  Or.elim (h.drop_high hz hs hf hh) id id

theorem Peak.equal_cube (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) :
    a (z-1)^3<36*modulus z := by
  have ht := h.equal_fall hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1,Nat.pow_succ,Nat.pow_two]
  exact (h.crossing (by omega)).two_falls ht ht

end A211384Rounding
#print axioms A211384Rounding.Crossing.before_product
#print axioms A211384Rounding.Crossing.before_strict
#print axioms A211384Rounding.Crossing.two_falls
#print axioms A211384Rounding.Peak.equal_fall
#print axioms A211384Rounding.Peak.equal_cube
