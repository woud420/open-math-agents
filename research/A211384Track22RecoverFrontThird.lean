import A211384Track22RecoverFrontDouble

/-!
# A short final interval at a multiple of three
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.scaled_price (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (hu : 3*b ≤ q) (hv : 2*b ≤ i) (ht : 2*z ≤ i)
    (he : i*q < (y+1)*b) (hm : modulus y ≤ c*a q) :
    dropAt z y*a z < c*a b := by
  have hn := h.floor
  have hh := h.previous hb hv hu (by omega : y < n) he
  have hi := (Nat.mul_le_mul_right _ (term_mono ht)).trans hh
  have hk := ((h.debit hy).2.trans_le (Nat.mul_le_mul_right _ hm))
  have hg := Nat.mul_lt_mul_of_pos_right hk (positive (by omega : 0 < b))
  have hl := Nat.mul_le_mul_left (dropAt z y*a z) hi
  apply Nat.lt_of_mul_lt_mul_right (a:=a (2*z)*a q)
  apply hl.trans_lt
  exact (le_of_eq (by ac_rfl)).trans_lt (hg.trans_eq (by ac_rfl))

theorem FirstTilt.third_price (h : FirstTilt n z (2*z) (3*q)) (hy : z < q)
    (hb : 1 < b) (hu : 2*b ≤ q) (hv : 2*z ≤ 3*b)
    (hm : modulus (3*q) ≤ c*a q) :
    dropAt z (3*q)*a z < c*a b := by
  have hn := h.floor
  have hh := h.ternary_pre hb hu (by omega : 3*q < n)
  have hi := Nat.mul_le_mul_right (a q) hh
  rw [quot 3 q] at hi
  have hl := Nat.mul_le_mul_right (a q) (term_mono hv)
  have he := Nat.mul_le_mul_right (a b) hi
  rw [Nat.mul_right_comm (Q 3 b),quot] at he
  have hk := ((h.debit (by omega)).2.trans_le (Nat.mul_le_mul_right _ hm))
  have hg := Nat.mul_lt_mul_of_pos_right hk (positive (by omega : 0 < b))
  have hd := Nat.mul_le_mul_left (dropAt z (3*q)*a z) (hl.trans he)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (2*z)*a q)
  apply hd.trans_lt
  exact (le_of_eq (by ac_rfl)).trans_lt (hg.trans_eq (by ac_rfl))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.scaled_price
#print axioms A211384Rounding.LastFall.FirstTilt.third_price
