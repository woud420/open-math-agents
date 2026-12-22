import A211384Track22ActualEnd

/-!
# All semiprimes at the first slow binary power
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem binary_off (h : Binary j t) (hp : IsPrime p) (hq : IsPrime q)
    (he : p*q = t) (hl : p ≤ q) : p < 8 := by
  by_cases hh : 16 ≤ j
  · exact binary_semi h hh hp hq he hl
  apply lt_of_not_ge
  intro hu
  have hj := h.late
  have ht := he.le.trans_lt h.hi
  rcases (show j=12 ∨ j=13 ∨ j=14 ∨ j=15 by omega) with rfl | rfl | rfl | rfl
  · have hm : p < 64 := by
      apply lt_of_not_ge
      intro h₀
      have := (Nat.mul_le_mul h₀ (h₀.trans hl)).trans_lt ht
      exact (by decide : ¬ 64 * 64 < 2^12) this
    by_cases h8 : p ≤ 11
    · have h₁ := (Nat.mul_le_mul_right q (show 8 ≤ p by omega)).trans_lt ht
      apply binary_box h hp hq he h8 (by omega : q ≤ 511)
      rw [←table_sound 11 (by decide) (by decide),←table_sound 511 (by decide) (by decide)]
      decide +kernel
    by_cases h12 : p ≤ 37
    · have h₁ := (Nat.mul_le_mul_right q (show 12 ≤ p by omega)).trans_lt ht
      apply binary_box h hp hq he h12 (by omega : q ≤ 341)
      rw [←table_sound 37 (by decide) (by decide),←table_sound 341 (by decide) (by decide)]
      decide +kernel
    by_cases h38 : p ≤ 63
    · have h₁ := (Nat.mul_le_mul_right q (show 38 ≤ p by omega)).trans_lt ht
      apply binary_box h hp hq he h38 (by omega : q ≤ 107)
      rw [←table_sound 63 (by decide) (by decide),←table_sound 107 (by decide) (by decide)]
      decide +kernel
    omega
  · have hm : p < 91 := by
      apply lt_of_not_ge
      intro h₀
      have := (Nat.mul_le_mul h₀ (h₀.trans hl)).trans_lt ht
      exact (by decide : ¬ 91 * 91 < 2^13) this
    by_cases h8 : p ≤ 69
    · have h₁ := (Nat.mul_le_mul_right q (show 8 ≤ p by omega)).trans_lt ht
      apply binary_box h hp hq he h8 (by omega : q ≤ 1023)
      rw [←table_sound 69 (by decide) (by decide),←table_sound 1023 (by decide) (by decide)]
      decide +kernel
    by_cases h70 : p ≤ 90
    · have h₁ := (Nat.mul_le_mul_right q (show 70 ≤ p by omega)).trans_lt ht
      apply binary_box h hp hq he h70 (by omega : q ≤ 117)
      rw [←table_sound 90 (by decide) (by decide),←table_sound 117 (by decide) (by decide)]
      decide +kernel
    omega
  · have hm : p < 128 := by
      apply lt_of_not_ge
      intro h₀
      have := (Nat.mul_le_mul h₀ (h₀.trans hl)).trans_lt ht
      exact (by decide : ¬ 128 * 128 < 2^14) this
    by_cases h8 : p ≤ 127
    · have h₁ := (Nat.mul_le_mul_right q (show 8 ≤ p by omega)).trans_lt ht
      apply binary_box h hp hq he h8 (by omega : q ≤ 2047)
      rw [←table_sound 127 (by decide) (by decide),←table_sound 2047 (by decide) (by decide)]
      decide +kernel
    omega
  · have hm : p < 182 := by
      apply lt_of_not_ge
      intro h₀
      have := (Nat.mul_le_mul h₀ (h₀.trans hl)).trans_lt ht
      exact (by decide : ¬ 182 * 182 < 2^15) this
    by_cases h8 : p ≤ 137
    · have h₁ := (Nat.mul_le_mul_right q (show 8 ≤ p by omega)).trans_lt ht
      apply binary_box h hp hq he h8 (by omega : q ≤ 4095)
      rw [←table_sound 137 (by decide) (by decide),←table_sound 4095 (by decide) (by decide)]
      decide +kernel
    by_cases h138 : p ≤ 181
    · have h₁ := (Nat.mul_le_mul_right q (show 138 ≤ p by omega)).trans_lt ht
      apply binary_box h hp hq he h138 (by omega : q ≤ 237)
      rw [←table_sound 181 (by decide) (by decide),←table_sound 237 (by decide) (by decide)]
      decide +kernel
    omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.binary_off
