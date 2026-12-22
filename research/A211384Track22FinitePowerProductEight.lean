import A211384Track22FinitePowerProductAll

/-!
# Fixed modulus at the predecessor of every large prime square
-/

namespace A211384Rounding.PowerLoss

variable {p h J X B L Z : ℕ}

theorem twenty_four_prev (hp : p.Prime) (hl : 7 ≤ p) :
    216 ∣ a (p^2-1) := by
  have h : 3 ∣ p^2-1 := three_pred_square hp hl
  have h₁ := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have h₂ : 8 ∣ p^2-1 := by
    rw [←one_pow 2,Nat.pow_two_sub_pow_two]
    rcases (show 4 ∣ p-1 ∨ 4 ∣ p+1 by omega) with h₃|h₃
    · exact Nat.mul_dvd_mul (show 2 ∣ p+1 by omega) h₃
    · exact Nat.mul_dvd_mul h₃ h₁
  have h₃ := divides (show 24 ∣ p^2-1 by omega)
  rwa [show a 24=216 by decide +kernel] at h₃

theorem one_divisibility (hx : 7 ≤ X) (h3 : 3 ∣ X-1)
    (he : X=4*(L+1)) (hz : 4*Z=X*(X-1))
    (hd : 216 ∣ (X-2)*Z) :
    16 ∣ X ∧ 27 ∣ X-1 ∧ ¬2 ∣ L := by
  have h₁ := Nat.mul_dvd_mul_left 4 hd
  rw [Nat.mul_left_comm,hz] at h₁
  have h₂ : 27 ∣ X-1 := by
    have h₃ : Nat.Coprime 27 (X-2) := by
      rw [show 27=3^3 by rfl]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ X-2)).pow_left _
    have h₄ : Nat.Coprime 27 X := by
      rw [show 27=3^3 by rfl]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ X)).pow_left _
    exact h₄.dvd_of_dvd_mul_left (h₃.dvd_of_dvd_mul_left ((show 27 ∣ 4*216 by decide).trans h₁))
  obtain ⟨t,ht⟩ := (show 2 ∣ X-2 by omega)
  have h₃ := (show 2*16 ∣ 4*216 by decide).trans h₁
  rw [ht,Nat.mul_assoc] at h₃
  have h₄ := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp h₃
  have h₅ := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ t)).pow_left 4
  have h₆ := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ X-1)).pow_left 4
  have h₇ : 16 ∣ X := h₆.dvd_of_dvd_mul_right (h₅.dvd_of_dvd_mul_left h₄)
  exact ⟨h₇,h₂,by omega⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.twenty_four_prev
#print axioms A211384Rounding.PowerLoss.one_divisibility
