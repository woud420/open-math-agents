import A211384Track22FiniteGreedyOriginInterval

/-!
# A unique candidate denominator from earlier terms if the four simultaneous comparisons fail
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_width (h : Peak p q z) :
    slots p q z*modulus (p*q*z)<value p q z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv := Nat.mul_pos (Nat.zero_lt_of_lt hq) hz
  have hl := Nat.mul_lt_mul_of_pos_right (corner_num_slots hp hq hz).1
    (q_pos (Nat.zero_lt_of_lt hp) hz)
  rw [Nat.mul_assoc,corner_num_cross hp (by omega) hz,Nat.mul_left_comm] at hl
  have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left hl) (positive hv)
  rw [Nat.mul_assoc (slots ..),pitch hp hv,←Nat.mul_assoc p q] at ht
  exact ht

theorem Peak.origin_isolate (h : Peak p q z) (hx : OriginInterval p q z x y)
    (hw : y*lossDiv p q z≤slots p q z) :
    x*lossDiv p q z=riseNum p q z*y := by
  have hv := h.origin_interval
  exact origin_interval_exact hx.1 hv.1 hx.2.1 hx.2.2 hv.2.1 hv.2.2
    (le_trans (Nat.mul_le_mul_right _ hw) h.origin_width.le)

theorem Peak.origin_reduced (h : Peak p q z) (hx : OriginInterval p q z x y)
    (hc : x.Coprime y) (hw : y*lossDiv p q z≤slots p q z) :
    x=riseNum p q z ∧ y=lossDiv p q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hi := h.origin_isolate hx hw
  have hr : (riseNum p q z).Coprime (lossDiv p q z) :=
    residual_coprime_pair (q_pos hp (Nat.mul_pos hq hz))
  have hy : y=lossDiv p q z := Nat.dvd_antisymm
    (hc.symm.dvd_of_dvd_mul_left (by rw [hi];exact Nat.dvd_mul_left ..))
    (hr.symm.dvd_of_dvd_mul_left (by rw [←hi];exact Nat.dvd_mul_left ..))
  exact ⟨Nat.eq_of_mul_eq_mul_right hx.1 (by rwa [←hy] at hi),hy⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_width
#print axioms A211384Rounding.Peak.origin_isolate
#print axioms A211384Rounding.Peak.origin_reduced
