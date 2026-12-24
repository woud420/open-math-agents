import A211384Track22RecoverJumpInner

/-!
# A simultaneous rise at every prime factor above a cube threshold
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.rest_divisor (h : FirstTie n z x y)
    (hj : RestJump z t i) (hz : 8838*8838 ≤ z) (hl : 2*t ≤ 3*z)
    (hs : s.Prime) (he : i=r*s) (hr : 1 < r) (hc : 18*z ≤ s^3) :
    Q r s < 36*(t-z)*(Q r s-Q r (s-1)) := by
  have hf := h.floor
  have ht := hj.right
  have hv := lt_index hr hs.pos
  have hh : 324 ≤ s := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh.le 3
    omega
  have ha := h.prior.small_cube hh (by omega)
  rw [show s^3=s*s*s by ring] at hc
  exact hj.factor hr hs (by omega) he (by omega)

theorem FirstTie.rest_pair (h : FirstTie n z x y)
    (hj : RestJump z t i) (hz : 8838*8838 ≤ z) (hl : 2*t ≤ 3*z)
    (he : i=r*s) (hr : 1 < r) (hs : s.Prime) (hc : r ≤ s) :
    Q r s < 36*(t-z)*(Q r s-Q r (s-1)) := by
  have hx := hj.left
  have hm := Nat.mul_le_mul_right s hc
  have ha : 18 ≤ s := by
    by_contra! ha
    have := Nat.mul_le_mul ha.le ha.le
    omega
  apply h.rest_divisor hj hz hl hs he hr
  rw [pow_succ',sq]
  exact Nat.mul_le_mul ha (by omega)

theorem RestJump.small_factor (hj : RestJump z t i) (hp : 1 < r)
    (hs : s.Prime) (hh : 3 ≤ s) (hi : i=r*s) (hd : Q r s ≤ Q r (s-1)) :
    a s < 18*(t-z) := by
  have hh' := half_lift hp hs hh hd
  rw [←hi] at hh'
  have ht := (term_mono hj.right).trans_lt hj.jump
  have ha := hh'.trans_lt ht
  exact Nat.lt_of_mul_lt_mul_right ha

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.rest_divisor
#print axioms A211384Rounding.LastFall.FirstTie.rest_pair
#print axioms A211384Rounding.LastFall.RestJump.small_factor
