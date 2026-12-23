import A211384Track22RecoverFrontSlow

/-!
# A strict upper bound on the right side of a first comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.front_eight (h : FirstTilt n z (2*z) (3*q))
    (hp : q.Prime) (hz : 75 ≤ z) : 3*q < 8*z := by
  by_contra! hi
  have hn := h.floor
  have hy := h.small.2
  have hu := (h.loss_cost (by omega)).1
  have hm := (Nat.le_mul_of_pos_left _ hu).trans_lt (h.middle_slow hp (by omega))
  have hh := h.upper_slow (by omega) (by omega : 3*z ≤ 4*z) (by omega)
  have hc := semi_mod threePrime (prime_iff.mpr hp)
  rw [show a 3=4 by decide] at hc
  have hg := h.by_two (by omega : 150 ≤ 2*z) (by omega)
  rw [show 2*(2*z)=4*z by omega] at hg
  have ht := term_mono (by omega : q ≤ 3*z)
  have hs := (Nat.le_mul_of_pos_left _ hu).trans_lt hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.front_eight
