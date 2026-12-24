import A211384Track22RecoverSlowReturn

/-!
# Every quotient from twice the base through the prime is small
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.slow_high_band (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hi : 2*z ≤ i) (hl : i ≤ q) :
    181*Q 2 i < Q 2 z := by
  have hg := h.tri_gain hz (by omega)
  have ht := (h.slow_charge hp (by omega) (by omega) hd).2.2.2.2
  have hb := h.box.2
  have hs := h.slow_middle hp (by omega) hu hd
  have hh := term_mono (by omega : q ≤ 3*z)
  have hw := term_mono (Nat.mul_le_mul_left 2 hl)
  rw [←quot 2 i,←quot 2 q] at hw
  have hr := (Nat.mul_le_mul_left _ (term_mono hi)).trans (hw.trans
    (Nat.mul_le_mul_left _ (by omega : a q ≤ 2*a (2*z))))
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hr
  have := Nat.le_of_mul_le_mul_right hr (positive (by omega))
  omega

theorem FirstTie.slow_separation (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) :
    181*a (4*z)*a z < a (2*z)^2 := by
  have hh := h.slow_high_band hp hz hu hd le_rfl hu
  have ht := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0 < 2*z))
  rw [Nat.mul_assoc,quot,show 2*(2*z)=4*z by omega] at ht
  have hl := Nat.mul_lt_mul_of_pos_right ht (positive (by omega : 0 < z))
  rwa [Nat.mul_right_comm (Q 2 z),quot,←sq] at hl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.slow_high_band
#print axioms A211384Rounding.LastFall.FirstTie.slow_separation
