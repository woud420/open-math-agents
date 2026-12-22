import A211384Track22FinitePowerProductHalf

/-!
# A direct square formula from the last quotient alone

At excess one write X=2Y. Then a(p²−1)=Y(2B−1) for B=Q_p(p).
Its divisibility by 216 implies 16|X. At a unit step with
even exponent and p≥7, the last excess is even and never
two modulo three, hence is zero or four modulo six.
-/

namespace A211384Rounding.PowerLoss

variable {p k h : ℕ}

theorem cube_sixteen (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2)=a p+1)
    (hu : a (p^3)=a (p^3-1)+1) :
    16 ∣ a p ∧ 2*a (p^2-1) = a p*(2*Q p p-1) := by
  have h₁ := cube_half_jump hp hl ht hu
  have h₂ := term_mono (Nat.sub_le (p^2) 1)
  have h₃ := quot p p
  rw [←sq,Nat.mul_comm] at h₃
  have h₄ : 2*a (p^2-1) = a p*(2*Q p p-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_left_comm,h₃]
    omega
  have h₅ := (show 16 ∣ 2*216 by decide).trans (Nat.mul_dvd_mul_left 2 (twenty_four_prev hp hl))
  rw [h₄] at h₅
  have := q_pos hp.pos hp.pos
  have h₆ := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by omega : ¬2 ∣ 2*Q p p-1)).pow_left 4
  exact ⟨h₆.dvd_of_dvd_mul_right h₅,h₄⟩

theorem even_exponent_residue (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^k)=a p+h)
    (hu : a (p^(k+1))=a (p^(k+1)-1)+1) (hk : 2 ∣ k+1) :
    h%6=0 ∨ h%6=4 := by
  have h₁ := (power_excess_coprime hp (by omega) ht hu).2
  have h₂ : 2 ∣ h := by
    by_contra H
    exact (power_odd_excess hp hl ht H hu).2.2 hk
  have h₃ : h%6 ≠ 2 := by
    intro hf
    apply h₁
    exact ⟨2*(h/6)+1,by omega⟩
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_sixteen
#print axioms A211384Rounding.PowerLoss.even_exponent_residue
