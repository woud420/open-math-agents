import A211384Track22FinitePowerProductChain

/-!
# Starting the quotient comparison at three

For p≥7 prime and no earlier exception, the multiplier Q_3(p)
is at least five. It is a multiple of 4/gcd(4,a(p)). Thus the
quotient Q_p(3) exceeds a(p) with an explicit proportional margin.
-/

namespace A211384Rounding.PowerLoss

variable {p x d y i j c k r n : ℕ}

theorem price_three (hp : p.Prime) (hl : 7 ≤ p)
    (hh : 3*p < n) (hn : ¬Earlier n) :
    5 ≤ Q 3 p ∧ 4 ∣ Q 3 p*a p ∧ Q 3 p * a p = 4 * Q p 3 := by
  have h₁ := strict_index (show 2*p < 3*p by omega)
  have h₂ := two_low hp (by omega)
  have h₃ := quot 3 p
  have ha := quot p 3
  rw [Nat.mul_comm p 3,show a 3=4 by decide,Nat.mul_comm] at ha
  have hb := h₃.trans ha.symm
  refine ⟨?_,hb ▸ Nat.dvd_mul_right ..,hb⟩
  have h₄ := Nat.lt_of_mul_lt_mul_right ((h₂.trans_lt h₁).trans_eq h₃.symm)
  by_contra! h
  rw [show Q 3 p = 4 by omega] at h₃
  have hx := three_start hp hl h₃.symm
  have hn' : 3*p ≠ 25 := by omega
  apply hn
  refine ⟨3*p,hh,by omega,Nat.not_prime_mul (by decide) hp.ne_one,by omega,hn',?_⟩
  simpa only [a_eq] using hx

theorem price_margin (hp : p.Prime) (hl : 7 ≤ p)
    (hh : 3*p < n) (hn : ¬Earlier n) :
    5*a p ≤ 4*Q p 3 ∧ (¬4 ∣ a p → 3*a p ≤ 2*Q p 3) ∧
      (¬2 ∣ a p → 2*a p ≤ Q p 3) := by
  obtain ⟨h₁,h₂,h₃⟩ := price_three hp hl hh hn
  have H (d : ℕ) (hd : d ≤ Q 3 p) : d*a p ≤ 4*Q p 3 :=
    (Nat.mul_le_mul_right _ hd).trans_eq h₃
  refine ⟨H _ h₁,?_,?_⟩
  · intro hi
    have h₄ : Q 3 p ≠ 5 := by intro h;rw [h] at h₂;omega
    have := H 6 (by omega)
    omega
  · intro hi
    have h₄ : Q 3 p ≠ 5 := by intro h;rw [h] at h₂;omega
    have h₅ : Q 3 p ≠ 6 := by intro h;rw [h] at h₂;omega
    have h₆ : Q 3 p ≠ 7 := by intro h;rw [h] at h₂;omega
    have := H 8 (by omega)
    omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.price_margin
