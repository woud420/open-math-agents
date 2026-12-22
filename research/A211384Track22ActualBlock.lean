import A211384Track22ActualRise

/-!
# Restrictions on semiprimes at a binary crossing
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

abbrev Binary (j t : ℕ) := Critical 2 credit 3 11 j t

theorem binary_divisor (h : Binary j t) (hh : 16 ≤ j) (hp : 8 ≤ p)
    (hl : p < 1024) (hm : p*q ≤ t) :
    a p*a q < modulus t := by
  obtain ⟨k,hk,hk',h₀,h₁⟩ := smaller_binary hp hl
  have ha := (Nat.mul_le_mul_right q h₀).trans hm
  by_cases he : 11+k ≤ j
  · exact h.cut he (by omega) ha h₁ seed_power
  have hu := ha.trans_lt h.hi
  have hw : 2^j ≤ 2^k * 2^11 := by
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hv : q ≤ 2^11 := (Nat.lt_of_mul_lt_mul_left (hu.trans_le hw)).le
  exact h.middle (by omega) hv (((term_mono (show p ≤ 2048 by omega)).trans seed_new).trans
    (Nat.pow_le_pow_right (by decide) (by omega))) seed_power

theorem binary_semi (h : Binary j t) (hh : 16 ≤ j)
    (hp : IsPrime p) (hq : IsPrime q) (he : p*q = t) (hl : p ≤ q) :
    p < 8 := by
  apply lt_of_not_ge
  intro hs
  have hw := h.semi le_rfl hp hq he hl
  have hx := binary_divisor h hh hs hw he.le
  rw [← he] at hx
  exact hx.not_ge (semi_mod hp hq)

theorem binary_odd (h : Binary j t) (hh : 16 ≤ j)
    (hp : IsPrime p) (hq : IsPrime q) (he : p*q = t) (hl : p ≤ q)
    (ht : ¬ 2 ∣ t) (hu : ¬ 3 ∣ t) :
    p = 5 ∨ p = 7 := by
  have hs := binary_semi h hh hp hq he hl
  have hx := hp.large
  have h₁ : ¬ 2 ∣ p := fun h => ht (by rw [←he];exact h.trans (Nat.dvd_mul_right ..))
  have h₂ : ¬ 3 ∣ p := fun h => hu (by rw [←he];exact h.trans (Nat.dvd_mul_right ..))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.binary_divisor
#print axioms A211384Rounding.LastFall.binary_semi
#print axioms A211384Rounding.LastFall.binary_odd
