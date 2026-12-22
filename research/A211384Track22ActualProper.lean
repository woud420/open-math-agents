import A211384Track22ActualCutoff

/-!
# Bounding the smaller factor at a first doubling loss
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.relative (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (ht : k*(2*z) ≤ y) : Q k (2*z) * a z < modulus y := by
  have hz := h.base
  obtain ⟨_,hd,hu,_⟩ := h.binary hy
  have hb := (term_mono ht).trans_lt
    (crossing_limit (by decide : 0 < 2) (by omega) hu hd)
  rw [←quot k (2*z),←quot 2 z,Nat.mul_left_comm] at hb
  exact Nat.lt_of_mul_lt_mul_left hb

theorem FirstTilt.binary_factor (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (hp : 9 ≤ p) (hq : 384 ≤ q) (he : p*q=y) :
    a p * a q < modulus y := by
  have hz := h.base
  have hn := h.floor
  have hh := h.small.2
  by_cases hh' : y < 4*z
  · exact (h.by_factor hq (by omega : p*q < 4*z) (by omega) (by omega)).trans
      (h.binary hy).2.2.2.2
  have hl := Nat.mul_le_mul_right q hp
  have ht := h.relative (k:=2) hy (by omega)
  have hd := h.by_two (by omega : 150 ≤ 2*z) (by omega)
  rw [←quot 2 (2*z)] at hd
  have hc := Nat.le_of_mul_le_mul_right hd (positive (by omega))
  by_cases hl' : 27 ≤ p
  · have hb := h.previous (by decide : 1 < 9) (by omega : 18 ≤ q)
      hl' (by omega : z < n) (by
        rw [Nat.mul_comm q p,Nat.add_mul,Nat.one_mul,Nat.mul_comm z 9]; omega)
    rw [Nat.mul_comm (a q),Nat.mul_comm (a z),show a 9=20 by decide] at hb
    exact hb.trans_lt ((Nat.mul_le_mul_right _ (by omega : 20 ≤ Q 2 (2*z))).trans_lt ht)

  have hh₁ := term_mono (by omega : p ≤ 26)
  rw [show a 26 = 225 by decide +kernel] at hh₁
  have hx := h.binary_pre (by decide : 1 < 225) (by omega : 3*225 ≤ 2*z) (by omega)
  have hr : 225 ≤ Q 2 225 := by
    rw [Q,←table_sound 225 (by decide) (by decide),
      ←table_sound (2*225) (by decide) (by decide)]
    decide +kernel
  exact (Nat.mul_le_mul (hh₁.trans (hr.trans hx)) (term_mono (by omega : q ≤ z))).trans_lt ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.relative
#print axioms A211384Rounding.LastFall.FirstTilt.binary_factor
