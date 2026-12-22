import A211384Track22ActualProduct

/-!
# Two simultaneous slow intervals at a semiprime crossing
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.ternary_pre (h : FirstTilt n z x y)
    (hb : 1 < b) (hs : 2*b ≤ t) (ht : 3*t < n) : Q 3 b ≤ Q 3 t := by
  have hv := h.previous hb hs le_rfl ht (by
    rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul]; omega)
  rw [←quot 3 b,←quot 3 t,Nat.mul_left_comm,Nat.mul_assoc] at hv
  exact Nat.le_of_mul_le_mul_right hv
    (Nat.mul_pos (positive (by omega)) (positive (by omega)))

theorem FirstTilt.transfer (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (hl : b ≤ z) : a (3*b)*a z < a y*a b := by
  obtain ⟨hn,hd,hu,_⟩ := h.binary hy
  have hz := h.base
  have hh := h.ternary_pre hb (by omega : 2*b ≤ 2*z) (by omega)
  have hi := Nat.mul_le_mul_right (a (2*z)) hh
  rw [quot 3 (2*z)] at hi
  have ht := (Nat.mul_le_mul_right (a z)
    (hi.trans (term_mono (by omega : 3*(2*z) ≤ n)))).trans_lt h.loss
  rw [Nat.mul_comm (Q _ _),Nat.mul_assoc] at ht
  have hv := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left ht)
    (positive (by omega : 0 < b))
  rwa [Nat.mul_right_comm,quot] at hv

theorem FirstTilt.intervals (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (hl : b ≤ z) (hu : 2*z ≤ 3*b) :
    a z*a z < modulus y*a b ∧ a y*a z < modulus y*a (2*z) := by
  have hz := h.base
  have hs := h.transfer hy hb hl
  have he := (Nat.mul_le_mul_right (a z) (term_mono hu)).trans_lt hs
  obtain ⟨_,hd,hh,_⟩ := h.binary hy
  have hc := Nat.mul_lt_mul_of_pos_right
    (crossing_limit (by decide : 0 < 2) (by omega : 3 ≤ y) hh hd)
    (positive (by omega : 0 < z))
  rw [Nat.mul_comm (Q _ _),Nat.mul_assoc,quot] at hc
  refine ⟨?_,hc⟩
  have hi := (Nat.mul_lt_mul_of_pos_right he (positive (by omega : 0 < z)))
  rw [Nat.mul_right_comm (a y)] at hi
  have hj := hi.trans (Nat.mul_lt_mul_of_pos_right hc (positive (by omega : 0 < b)))
  rw [Nat.mul_assoc,Nat.mul_comm (modulus y),Nat.mul_assoc] at hj
  exact Nat.lt_of_mul_lt_mul_left hj

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.ternary_pre
#print axioms A211384Rounding.LastFall.FirstTilt.transfer
#print axioms A211384Rounding.LastFall.FirstTilt.intervals
