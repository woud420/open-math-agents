import A211384Track22SpanRoof

/-!
# The quotient at the top loses at least half in a single step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.before_top (h : Crossing p q z) :
    previousRow p q z≤Q p (q*z-1)*a (q*z-1)+a (p*q) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have ht := Nat.mul_le_mul_right (a (q*(z-1))) h.previous
  rw [quot p (q*(z-1)),←quot q (z-1),←Nat.mul_assoc] at ht
  rw [previousRow,quot]
  exact Nat.add_le_add_right (Nat.le_trans ht
    (term_mono (Nat.mul_le_mul_left p (prev_index hq (by omega))))) _

theorem Crossing.half_step (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    2*Q p (q*z)*a (q*z-1)<previousRow p q z := by
  have hz := h.hz
  have hq := h.hq
  have ht := h.side_top hb hs hf
  rw [Nat.mul_assoc p q z,←quot p (q*z),Nat.mul_right_comm,←Nat.mul_assoc 2,←Nat.mul_assoc] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem Crossing.half_integer (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : p<z) : 2*Q p (q*z)≤Q p (q*z-1) := by
  have ha := h.half_step hb hs hf
  have ht := Nat.mul_lt_mul_of_pos_left hl (by have := h.hq;omega : 0<q)
  rw [Nat.mul_comm q p] at ht
  have hv := term_mono (by omega : p*q≤q*z-1)
  have he := h.before_top
  apply Nat.le_of_not_lt
  intro hi
  have hh := Nat.mul_le_mul_right (a (q*z-1)) (by omega : Q p (q*z-1)+1≤2*Q p (q*z))
  rw [Nat.succ_mul] at hh
  omega


theorem Crossing.half_block (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (_hu : i<q*z) :
    2*Q p (q*z)*a (q*z-1)<Q p i*a i+a (p*q) := by
  have hz := h.hz
  have ht := Nat.mul_le_mul_right (a (q*(z-1))) h.previous
  rw [quot p (q*(z-1)),←quot q (z-1),←Nat.mul_assoc] at ht
  rw [quot]
  have hv := term_mono (Nat.mul_le_mul_left p hl)
  exact Nat.lt_of_lt_of_le (h.half_step hb hs hf)
    (Nat.add_le_add_right (Nat.le_trans ht hv) _)

theorem Crossing.half_all (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) (hp : p<z) :
    2*Q p (q*z)≤Q p i := by
  have ht := h.half_block hb hs hf hl hu
  have h₁ := Nat.mul_le_mul_left q (by omega : p≤z-1)
  rw [Nat.mul_comm q p] at h₁
  have h₂ := term_mono (by omega : p*q≤i)
  have h₃ := Nat.mul_le_mul_left (2*Q p (q*z)) (term_mono (by omega : i≤q*z-1))
  apply Nat.le_of_not_lt
  intro hi
  have hv := Nat.mul_le_mul_right (a i) (by omega : Q p i+1≤2*Q p (q*z))
  rw [Nat.succ_mul] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.Crossing.before_top
#print axioms A211384Rounding.Crossing.half_step
#print axioms A211384Rounding.Crossing.half_integer
#print axioms A211384Rounding.Crossing.half_block
#print axioms A211384Rounding.Crossing.half_all
