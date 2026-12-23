import A211384Track22RecoverNarrowTop

/-!
# A large multiplicative recovery required in each quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.many_levels (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hm : modulus y ≤ b*a q) (ht : a (2*q) ≤ 58*a i) (hl : p*i ≤ y)
    (hq : 4419 ≤ q) (hs : 2*q < n) :
    2^19*Q p i < 58*(b*Q 2 z) := by
  have hz := h.base
  have hv := (h.debit hy).2.trans_le (Nat.mul_le_mul_right _ hm)
  rw [←quot 2 z,←Nat.mul_assoc (b*a q)] at hv
  have hx := Nat.lt_of_mul_lt_mul_right hv
  have hh := (Nat.le_mul_of_pos_left _ (h.loss_cost hy).1).trans_lt hx
  have hb := double_record.trans (h.binary_pre (by decide) (by omega : 3*1473 ≤ q) hs)
  have ha := Nat.mul_le_mul_right (a q) hb
  rw [quot] at ha
  have hi := Nat.mul_le_mul_left (Q p i) (ha.trans ht)
  rw [Nat.mul_left_comm (Q p i) 58,quot] at hi
  have hu := hi.trans_lt (Nat.mul_lt_mul_of_pos_left
    ((term_mono hl).trans_lt hh) (by decide : 0 < 58))
  rw [←Nat.mul_assoc (Q p i),Nat.mul_comm (Q p i),Nat.mul_right_comm b,
    ←Nat.mul_assoc 58] at hu
  exact Nat.lt_of_mul_lt_mul_right hu

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.many_levels
