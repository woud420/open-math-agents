import A211384Track22ActualSixHalfFactor

/-!
# Forcing the large midpoint and comparing its quotient with the original term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.half_gain (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hs : 2*s=3*z-1)
    (hb : 1 < b) (ht : 2*z ≤ 3*b) (hk : 2*b < s) (hw : 1 < w) (hv : 3*w ≤ b) :
    Q 2 w * (21*a z) < 46*a (s-1) := by
  have hx := (h.six_extra hp hz hu).2.1
  have hl := (h.six_interval_bound hp hz hu.le hb (by omega) ht).2.1 hx
  have hn := h.six_eq
  have hu' := h.binary_pre hw hv (by omega : 2*b < n)
  have hi := Nat.mul_lt_mul_of_pos_left hl (q_pos (by decide : 0 < 2) (by omega : 0 < w))
  rw [Nat.mul_left_comm (Q 2 w) 46] at hi
  have ha := Nat.mul_le_mul_right (a b) hu'
  rw [quot] at ha
  exact hi.trans_le (Nat.mul_le_mul_left _ (ha.trans (term_mono (by omega))))

theorem FirstTilt.half_large (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hs : 2*s=3*z-1) :
    6*a z < a (s-1) ∧ (225 ≤ z → 10*a z < a (s-1)) := by
  have hf' : 14 ≤ Q 2 32 := by
    rw [Q,←table_sound 32 (by decide) (by decide),
      ←table_sound (2*32) (by decide) (by decide)]
    decide +kernel
  let b := (2*z+2)/3
  have hb : 1 < b ∧ 2*z ≤ 3*b ∧ 2*b < s := by unfold b; omega
  constructor
  · have hh := h.half_gain hp hz hu hs hb.1 hb.2.1 hb.2.2 (by decide : 1 < 32) (by omega)
    have := Nat.mul_le_mul_right (21*a z) hf'
    omega
  intro hz'
  have hh := h.half_gain hp hz hu hs hb.1 hb.2.1 hb.2.2 (by decide : 1 < 50) (by omega)
  have := Nat.mul_le_mul_right (21*a z) binary_at_fifty
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_gain
#print axioms A211384Rounding.LastFall.FirstTilt.half_large
