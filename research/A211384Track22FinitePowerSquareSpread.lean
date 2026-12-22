import A211384Track22FinitePowerSquareFour

/-!
# Strict increases in the doubling quotient

At any odd prime s with a(s(s−1)) = a(s)a(s−1),
the quotient Q(2,s) is at most a(s)-1. Thus it cannot
have gone down at s. A common divisor test excludes equality.
-/

namespace A211384Rounding.PowerLoss

variable {p s t i : ℕ}

theorem adjacent_nonfall (hs : s.Prime) (hs₃ : 3 ≤ s)
    (hh : adjacentExact s) : Q 2 (s-1) ≤ Q 2 s := by
  have h := prime_step (prime_iff.mpr hs) hs₃
  have hl := adjacent_row hs hs₃ hh (orbit_even_pred (prime_iff.mpr hs) hs₃)
  rw [h,Nat.add_sub_cancel] at hl
  have hu := Nat.le_of_dvd (positive (by omega : 0 < s-1)) hl
  have h₁ := strict_index (show 2*(s-1) < 2*s by omega)
  rw [← quot,← quot 2 s,h,Nat.mul_add,Nat.mul_one] at h₁
  by_contra! he
  have h₂ := Nat.mul_le_mul_right (a (s-1)) (show Q 2 s+1 ≤ Q 2 (s-1) by omega)
  rw [Nat.succ_mul] at h₂
  omega

theorem adjacent_rise (hp : p.Prime) (hx : (a p).Prime)
    (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s ≤ p)
    (ha : a p+1 < 2*a s) (hh : adjacentExact s) :
    Q 2 (s-1) < Q 2 s := by
  have h := adjacent_nonfall hs hs₃ hh
  have h₁ := cross_gcd hp hx he hs hs₃ hl ha hs hs₃ hl ha
  have h₂ := two_low hs hs₃
  rw [← quot 2 s] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (positive hs.pos)
  apply h.lt_of_ne
  intro hd
  rw [hd,Nat.gcd_self] at h₁
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h₁

theorem high_rise (hp : p.Prime) (hx : (a p).Prime)
    (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : 3*a p+4 ≤ 4*a s) :
    Q 2 (s-1) < Q 2 s ∧ Q 2 s ∣ a p-a s := by
  have hh := earlier_near he hs hs₃ hl ha
  obtain ⟨h₁,_⟩ := opposite_double hp (by omega) hx he hs hs₃ hl.le (by omega)
  have h₂ := adjacent_row hs hs₃ hh (orbit_even_pred (prime_iff.mpr hs) hs₃)
  have h₃ := Nat.dvd_sub h₁ h₂
  have := strict_index hl
  have := positive hs.pos
  rw [show a p-1-(a s-1)=a p-a s by omega] at h₃
  exact ⟨adjacent_rise hp hx he hs hs₃ hl.le (by omega) hh,h₃⟩

theorem double_row_gap (hp : p.Prime) (hx : (a p).Prime)
    (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : 3*a p+4 ≤ 4*a s) :
    Nat.lcm (stride p) (Q 2 s) ≤ a p-a s :=
  Nat.le_of_dvd (Nat.sub_pos_of_lt (strict_index hl))
    (Nat.lcm_dvd (stride_gap hp hx he hs hs₃ hl (by omega))
      (high_rise hp hx he hs hs₃ hl ha).2)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.double_row_gap
