import A211384Track22ActualSixFlat

/-!
# Transferring a short interval to earlier indices at the boundary six
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.six_earlier_ratio (h : FirstTilt n z (2*z) (3*z))
    (hb : 1 < b) (hl : b < z) (ht : 2*z ≤ 3*b) :
    a (2*z-1) < Q 3 (2*z)*a b := by
  have hz := h.base
  have hv := (h.six_before hb hl).2.2
  have hh := Nat.mul_le_mul_right (a (2*z-1)) hv
  rw [quot] at hh
  have hw := hh.trans_lt (strict_index (show 3*(2*z-1) < 3*(2*z) by omega))
  have hi := Nat.mul_lt_mul_of_pos_right hw (positive (show 0 < b by omega))
  rw [Nat.mul_right_comm,quot,←quot 3 (2*z),Nat.mul_right_comm (Q 3 (2*z))] at hi
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right _ (term_mono ht)).trans_lt
    (by rwa [Nat.mul_comm (Q 3 (2*z)*a b)] at hi))

theorem FirstTilt.six_earlier_prime (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hb : 1 < b) (hl : b < z) (ht : 2*z ≤ 3*b) :
    (Q 2 z - 3)*a z < Q 3 (2*z)*a b := by
  refine lt_of_le_of_lt ?_ (h.six_earlier_ratio hb hl ht)
  have he := Nat.mul_le_mul_right (a z) (six_price hp).2
  rw [pitch (by decide : 1 < 2) hp.pos] at he
  have hz := hp.two_le
  have hs := step_le (show 3 ≤ 2*z by omega)
  rw [Nat.sub_mul,quot]
  omega

theorem FirstTilt.six_binary_bound (h : FirstTilt n z (2*z) (3*z)) (hz : 150 ≤ z) :
    24 ≤ Q 2 z := by
  have hn := h.six_eq
  have hs := h.by_two hz (by omega)
  rw [←quot] at hs
  exact Nat.le_of_mul_le_mul_right hs (positive (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_earlier_ratio
#print axioms A211384Rounding.LastFall.FirstTilt.six_earlier_prime
#print axioms A211384Rounding.LastFall.FirstTilt.six_binary_bound
