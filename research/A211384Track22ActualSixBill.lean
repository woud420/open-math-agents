import A211384Track22ActualSixLoss

/-!
# At prime base a last-step fall leaves three rational ratios
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem six_price (hp : z.Prime) : K 3 z ≤ 4 ∧ K 2 z ≤ 3 := by
  have h₁ := semi_mod (prime_iff.mpr Nat.prime_three) (prime_iff.mpr hp)
  have h₂ := semi_mod (prime_iff.mpr Nat.prime_two) (prime_iff.mpr hp)
  rw [←pitch (by decide : 1 < 3) hp.pos,show a 3=4 by decide] at h₁
  rw [←pitch (by decide : 1 < 2) hp.pos,show a 2=3 by decide] at h₂
  exact ⟨Nat.le_of_mul_le_mul_right h₁ (positive hp.pos),
    Nat.le_of_mul_le_mul_right h₂ (positive hp.pos)⟩

theorem FirstTilt.six_balance (h : FirstTilt n z (2*z) (3*z)) :
    (Q 2 z-Q 2 (3*z))*Q 3 z = (Q 3 z-Q 3 (2*z))*Q 2 z := by
  have hz := h.base
  rw [Nat.sub_mul,Nat.sub_mul,switch_products 2 3 z (by omega),Nat.mul_comm (Q 2 z)]

theorem FirstTilt.six_options (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hu : Q 2 z ≤ Q 2 (3*z-1)) :
    (Q 2 z-Q 2 (3*z)=1 ∧ Q 3 z-Q 3 (2*z)=2 ∧ Q 3 z=2*Q 2 z) ∨
    (Q 2 z-Q 2 (3*z)=1 ∧ Q 3 z-Q 3 (2*z)=3 ∧ Q 3 z=3*Q 2 z) ∨
    (Q 2 z-Q 2 (3*z)=2 ∧ Q 3 z-Q 3 (2*z)=3 ∧ 2*Q 3 z=3*Q 2 z) := by
  have ho := quotient_strict hp.pos (show 2 < 3 by decide)
  have h₁ := h.six_balance
  have h₂ := h.six_loss
  have h₃ := (h.six_left hu).2
  have h₄ := (six_price hp).1
  have hm := Nat.mul_le_mul_left (Q 2 z-Q 2 (3*z)) ho.le
  rw [h₁] at hm
  have hs := Nat.le_of_mul_le_mul_right hm (q_pos (by decide : 0 < 2) hp.pos)
  have hn : Q 2 z-Q 2 (3*z) ≠ Q 3 z-Q 3 (2*z) := by
    intro he
    rw [←he] at h₁
    exact ho.ne (Nat.eq_of_mul_eq_mul_left (by omega) h₁.symm)
  rcases (show Q 3 z-Q 3 (2*z)=2 ∨ Q 3 z-Q 3 (2*z)=3 by omega) with hh|hh
  · have hh' : Q 2 z-Q 2 (3*z)=1 := by omega
    rw [hh,hh',Nat.one_mul] at h₁
    exact .inl ⟨hh',hh,h₁⟩
  rw [hh] at h₁
  rcases (show Q 2 z-Q 2 (3*z)=1 ∨ Q 2 z-Q 2 (3*z)=2 by omega) with hl|hl
  · rw [hl,Nat.one_mul] at h₁
    exact .inr (.inl ⟨hl,hh,h₁⟩)
  rw [hl] at h₁
  exact .inr (.inr ⟨hl,hh,h₁⟩)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.six_price
#print axioms A211384Rounding.LastFall.FirstTilt.six_balance
#print axioms A211384Rounding.LastFall.FirstTilt.six_options
