import A211384Track22FinitePowerProductSmall

/-!
# The factorization of the neighbor

Under excess one, W=a(p+1) divides X(X−1)/2. Thus
W=A B with 2A|X, B|X−1, A|δ and B|δ+1 for δ=W−X.
The predecessor is odd and p must be 11 modulo 12.
-/

namespace A211384Rounding.PowerLoss

variable {p h X W δ J Z : ℕ}

theorem right_factors (hx : 1<X) (hw : W=X+δ)
    (hW : W ∣ 2*Z) (he : 4*Z=X*(X-1)) (hX : 16 ∣ X) :
    ∃ A B, W=A*B ∧ 2*A ∣ X ∧ B ∣ X-1 ∧ A ∣ δ ∧ B ∣ δ+1 ∧ A.Coprime B := by
  have hh : W ∣ (X/2)*(X-1) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [←Nat.mul_assoc,show 2*(X/2)=X by omega,←he,show 4*Z=2*(2*Z) by omega]
    exact Nat.mul_dvd_mul_left 2 hW
  obtain ⟨A,B,hA,hB,hAB⟩ := Nat.dvd_mul.mp hh
  have h₁ := Nat.mul_dvd_mul_left 2 hA
  rw [show 2*(X/2)=X by omega] at h₁
  have h₂ := (Nat.dvd_mul_left A 2).trans h₁
  have h₃ := Nat.dvd_sub (Nat.dvd_mul_right A B) h₂
  have h₄ := Nat.dvd_sub (Nat.dvd_mul_left B A) hB
  rw [hAB,hw,Nat.add_sub_cancel_left] at h₃
  rw [hAB,hw,show X+δ-(X-1)=δ+1 by omega] at h₄
  exact ⟨A,B,hAB.symm,h₁,hB,h₃,h₄,((cop_prev hx).of_dvd_left h₂).of_dvd_right hB⟩

theorem even_prime_value (hp : p.Prime) (hl : 7 ≤ p)
    (hx : 2 ∣ a p) : p%12=11 ∧ 24 ∣ a (p+1) := by
  have h₁ := prime_step (prime_iff.mpr hp) (by omega)
  have h₂ : ¬3 ∣ p-1 := by
    intro h
    have := divides h
    rw [show a 3=4 by decide] at this
    omega
  have h₃ : ¬4 ∣ p-1 := by
    intro h
    have := divides h
    rw [show a 4=6 by decide +kernel] at this
    omega
  have h₄ : ¬3 ∣ p := by intro h;have := (Nat.dvd_prime hp).mp h;omega
  have h₅ := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have h₇ : 3 ∣ p+1 := by
    have h := three_pred_square hp hl
    rw [←one_pow 2,Nat.pow_two_sub_pow_two] at h
    exact (Nat.prime_three.dvd_mul.mp h).resolve_right h₂
  have h₈ : 4 ∣ p+1 := by omega
  have h₉ : 12 ∣ p+1 := (show Nat.Coprime 3 4 by decide).mul_dvd_of_dvd_of_dvd h₇ h₈
  have h₆ := divides h₉
  rw [show a 12=24 by decide +kernel] at h₆
  exact ⟨by omega,h₆⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.right_factors
#print axioms A211384Rounding.PowerLoss.even_prime_value
