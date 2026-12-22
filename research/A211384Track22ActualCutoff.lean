import A211384Track22ActualShorter
import A211384Track22ActualGreedy

/-!
# Effective margins using the earlier nonintegral comparisons
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem binary_at_fifty : 24 ≤ Q 2 50 := by
  rw [Q,←table_sound 50 (by decide) (by decide),
    ←table_sound (2*50) (by decide) (by decide)]
  decide +kernel

theorem FirstTilt.by_two (h : FirstTilt n z x y) (ht : 150 ≤ t) (hu : 2*t < n) :
    24*a t ≤ a (2*t) := by
  have hh := Nat.mul_le_mul_right (a t)
    (binary_at_fifty.trans (h.binary_pre (by decide) (by omega) hu))
  rwa [quot] at hh

theorem FirstTilt.inset (h : FirstTilt n z x y) (hp : 16 ≤ p) (hq : 150 ≤ q)
    (hu : p*q < 4*t) (ht : t < n) : a p * a q < a t := by
  have hd : 2*q < t := by
    have := Nat.mul_le_mul_right q hp
    omega
  have hb := h.previous (by decide : 1 < 8) hp (by omega) ht (by
    rw [←Nat.mul_assoc,Nat.mul_comm p 2,Nat.mul_assoc,Nat.add_mul,Nat.one_mul]; omega :
    p*(2*q)<(t+1)*8)
  rw [show a 8 = 18 by decide] at hb
  have ha := Nat.mul_le_mul_left (a p) (h.by_two hq (by omega))
  rw [Nat.mul_left_comm (a p)] at ha
  have := ha.trans hb
  have := positive (by omega : 0 < t)
  omega

theorem FirstTilt.by_factor (h : FirstTilt n z x y) (hq : 384 ≤ q)
    (hu : p*q < 4*t) (ht : t < n) (hp' : 8 ≤ p) : a p * a q < a t := by
  by_cases hh : 16 ≤ p
  · exact h.inset hh (by omega) hu ht
  have hd : 2*q < t := by
    have := Nat.mul_le_mul_right q hp'
    omega
  have ha := term_mono (by omega : p ≤ 15)
  rw [show a 15 = 56 by decide] at ha
  have hx := h.binary_pre (by decide : 1 < 128) (by omega : 3*128 ≤ q) (by omega)
  have hs : 56 ≤ Q 2 128 := by
    rw [Q,←table_sound 128 (by decide) (by decide),
      ←table_sound (2*128) (by decide) (by decide)]
    decide +kernel
  have hr := Nat.mul_le_mul_right (a q) (ha.trans (hs.trans hx))
  rw [quot] at hr
  have := gap hd.le
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.binary_at_fifty
#print axioms A211384Rounding.LastFall.FirstTilt.by_two
#print axioms A211384Rounding.LastFall.FirstTilt.inset
#print axioms A211384Rounding.LastFall.FirstTilt.by_factor
