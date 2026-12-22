import A211384Track22ActualEnough

/-!
# A comparison at every offset and a loss of at least one multiple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.offset (h : FirstTilt n z (3*z) (3*z)) (hj : 0 < j) (hj' : j ≤ z) :
    a (3*z-j)*a (3*z+j) < a (3*z)*(Q 3 (3*z)*a z) := by
  obtain ⟨hn,hd,_⟩ := h.square_three
  have hz := h.base
  have hv := h.previous hz (by omega : 2*z ≤ 3*z-j) (by omega : 3*z ≤ 3*z+j)
    (by omega : n-1<n) (by
      rw [Nat.sub_add_cancel (by omega),Nat.sub_mul,Nat.mul_add,Nat.mul_add,
        Nat.mul_comm j (3*z),Nat.mul_mul_mul_comm,←Nat.mul_assoc,show 3*3=9 by decide]
      have hb := Nat.mul_le_mul_right z (show 9 ≤ n by omega)
      have := Nat.mul_pos hj hj
      rw [hn] at hb ⊢
      omega)
  have he := Nat.mul_lt_mul_of_pos_right
    (by have := gap (by omega : n-1 ≤ n); omega : a (n-1)<a n)
    (positive (by omega : 0 < z))
  have hl := hv.trans_lt he
  rw [show n=3*(3*z) by omega,←quot 3 (3*z),Nat.mul_comm (Q _ _),Nat.mul_assoc] at hl
  exact hl

theorem FirstTilt.margin (h : FirstTilt n z (3*z) (3*z)) (hj : 0 < j) (hj' : j ≤ z) :
    a (3*z-j)*a (3*z+j) + a (3*z)*a z < a (3*z)*a (3*z) := by
  have hs := h.offset hj hj'
  have hh := Nat.mul_le_mul_right (a z) (show Q 3 (3*z)+1 ≤ Q 3 z from h.twin_three.2.1)
  rw [Nat.add_mul,Nat.one_mul,quot] at hh
  have ht := Nat.mul_le_mul_left (a (3*z)) hh
  rw [Nat.mul_add] at ht
  omega

theorem FirstTilt.left_rule (h : FirstTilt n z (3*z) (3*z))
    (hj : 0 < j) (hj' : j ≤ z) (hu : a (3*z) ≤ k*a z + a (3*z-j))
    (hf : k*k ≤ Q 3 z) :
    a (3*z+j) < a (3*z)+k*a z := by
  have hi := h.offset hj hj'
  rw [←quot 3 z] at hi hu
  have hv := side_gap h.twin_three.2.1 hu hf hi
  rwa [quot] at hv

theorem FirstTilt.wing (h : FirstTilt n z (3*z) (3*z))
    (hj : 0 < j) (hj' : j ≤ z) (hu : a (3*z) ≤ k*a z + a (3*z-j))
    (hf : k*k ≤ Q 3 z) :
    a (3*z+j) - a (3*z-j) < 2*k*a z := by
  have hs := h.left_rule hj hj' hu hf
  have ht := term_mono (show 3*z-j ≤ 3*z+j by omega)
  rw [Nat.mul_assoc]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.offset
#print axioms A211384Rounding.LastFall.FirstTilt.margin
#print axioms A211384Rounding.LastFall.FirstTilt.left_rule
#print axioms A211384Rounding.LastFall.FirstTilt.wing
