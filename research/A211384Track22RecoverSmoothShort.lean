import A211384Track22RecoverSmoothCommon

/-!
# A small modulus at the forced jump cannot pay the width when its factors exceed six
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.smooth_short (h : FirstTie n z x y)
    (hb : 4419 ≤ b) (hn : 3*b+1 < n)
    (hp : 7 ≤ p) (hq : p ≤ q) (he : p*q=3*b+1) :
    2*(a p*a q) < a b := by
  have hl := Nat.mul_le_mul_right q hp
  have hm : 2*q < b := by omega
  by_cases hh : 16 ≤ p
  · have hv : 3*128 ≤ q ∨ q < 384 := by omega
    rcases hv with hv|hv
    · have hg := (h.previous (by decide : 1 < 8) hh (by omega : 3*8 ≤ 2*q)
        (by omega : b < n) (by
          rw [←Nat.mul_assoc,Nat.mul_comm p 2,Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega :
          p*(2*q)<(b+1)*8)).resolve_right (by omega)
      rw [show a 8=18 by decide] at hg
      have hx := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 128) hv (by omega)
      have hu : 36 ≤ Q 2 128 := by
        rw [Q,←table_sound 128 (by decide) (by decide),
          ←table_sound (2*128) (by decide) (by decide)]
        decide +kernel
      have hd := Nat.mul_le_mul_right (a q) (show 36 ≤ Q 2 q by omega)
      rw [quot] at hd
      have ha := Nat.mul_le_mul_left (a p) hd
      rw [Nat.mul_left_comm] at ha
      omega
    have ha : 2*(a 384*a 384) < a 4096 := by
      rw [←table_sound 384 (by decide) (by decide),←table_sound 4096 (by decide) (by decide)]
      decide +kernel
    exact ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul (term_mono (by omega : p ≤ 384))
      (term_mono (by omega : q ≤ 384)))).trans_lt ha).trans_le (term_mono (by omega))
  have h₁ := Nat.mul_le_mul_right q (show p ≤ 15 by omega)
  have h₂ := term_mono (show p ≤ 15 by omega)
  rw [show a 15=56 by decide] at h₂
  have hr : 112 ≤ Q 2 192 := by
    rw [Q,←table_sound 192 (by decide) (by decide),
      ←table_sound (2*192) (by decide) (by decide)]
    decide +kernel
  have hv := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 192)
    (by omega : 3*192 ≤ q) (by omega)
  have hx := Nat.mul_le_mul_right (a q) (show 2*a p < Q 2 q by omega).le
  rw [Nat.mul_assoc,quot] at hx
  exact hx.trans_lt (PowerLoss.strict_index hm)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.smooth_short
