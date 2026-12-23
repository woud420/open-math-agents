import A211384Track22RecoverFrontThird

/-!
# Several slow intervals at a drop of the doubling quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.upper_slow (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (hi : 3*z ≤ i) (hl : 2*i ≤ y) :
    dropAt z y*a i < modulus y := by
  have hz := h.base
  have hn := h.floor
  have hb := Nat.mul_le_mul_right (a i) (h.binary_pre hz hi (by omega))
  rw [quot] at hb
  have hh := (h.debit hy).2
  rw [←quot 2 z,Nat.mul_comm (modulus y),Nat.mul_right_comm (Q 2 z)] at hh
  have he := Nat.lt_of_mul_lt_mul_right hh
  have ht := Nat.mul_le_mul_left (dropAt z y) (hb.trans (term_mono hl))
  rw [Nat.mul_left_comm] at ht
  exact Nat.lt_of_mul_lt_mul_left (ht.trans_lt he)

theorem FirstTilt.third_slow (h : FirstTilt n z (2*z) (3*q))
    (hp : q.Prime) (hb : 1 < b) (hu : 2*b ≤ q) (hv : 2*z ≤ 3*b)
    (hz : z < q) : dropAt z (3*q)*a z < 4*a b := by
  exact h.third_price hz hb hu hv (semi_mod threePrime (prime_iff.mpr hp))

theorem FirstTilt.middle_slow (h : FirstTilt n z (2*z) (3*q))
    (hp : q.Prime) (hu : 2*z ≤ q) :
    dropAt z (3*q)*a (3*z) < 4*a (2*z) := by
  have hz := h.base
  have hn := h.floor
  have hf := Nat.mul_le_mul_right (a q) (h.ternary_pre hz hu (by omega))
  rw [quot 3 q] at hf
  have hh := (h.debit (by omega)).2
  have hm : modulus (3*q) ≤ 4*a q := semi_mod threePrime (prime_iff.mpr hp)
  have hl := (Nat.mul_le_mul_right (a z) (Nat.mul_le_mul_left (dropAt z (3*q))
    hf)).trans_lt (hh.trans_le (Nat.mul_le_mul_right _ hm))
  rw [Nat.mul_right_comm 4] at hl
  apply Nat.lt_of_mul_lt_mul_right (a:=a q)
  rw [←quot 3 z]
  exact (le_of_eq (by ac_rfl)).trans_lt hl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.upper_slow
#print axioms A211384Rounding.LastFall.FirstTilt.third_slow
#print axioms A211384Rounding.LastFall.FirstTilt.middle_slow
