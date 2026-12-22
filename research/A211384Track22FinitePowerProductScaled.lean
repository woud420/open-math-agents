import A211384Track22FinitePowerProductSplit

/-!
# Retention and cancellation in the rows at p

For every divisor j of p−1 the quotient Q_j(p)
divides Q_j(p²). For any i dividing p+1 the quotient
Q_i(p−1) is coprime to all the Q_j(p²).
-/

namespace A211384Rounding.PowerLoss

variable {p h x y z i j Z : ℕ}

theorem SmallCube.retain (s : SmallCube p h x y z) (hp : p.Prime) (hl : 7 ≤ p)
    (hu : a (p^3) = a (p^3-1)+1)
    (ht : Q p (p^2)=a p+1) (hj : j ∣ p-1) : Q j p ∣ Q j (p^2) ∧ Q j (p^2) ∣ a p-1 := by
  have h₀ := prime_step (prime_iff.mpr hp) (by omega)
  have hh := above hp.one_lt
  have h₁ := near_prev hp hl ht (by omega) hu
  have h₂ := divides (Nat.mul_dvd_mul hj (Nat.dvd_refl (p^2)))
  rw [←quot j,h₁] at h₂
  have h₃ := Nat.dvd_of_mul_dvd_mul_right (positive (Nat.pow_pos hp.pos)) h₂
  have h₄ := divides (Nat.mul_dvd_mul hj (Nat.dvd_refl p))
  rw [←quot j,Nat.mul_comm (p-1),s.left,Nat.mul_comm (a p)] at h₄
  have h₅ := Nat.dvd_of_mul_dvd_mul_right (positive hp.pos) h₄
  have h₆ := (power_coprime hp hu (by decide : 2 ≤ 3)).symm.of_dvd_left h₅
  exact ⟨prev_chain (dvd_pow_self p (by decide : 2 ≠ 0)) h₆,by rwa [h₀,Nat.add_sub_cancel]⟩

theorem SmallCube.cancel (s : SmallCube p h x y z) (hp : p.Prime) (hl : 7 ≤ p)
    (he : a (p^2-1)=(a p-2)*Z) (hz : 4*Z=a p*(a p-1))
    (hi : i ∣ p+1) :
    Q i (p-1) ∣ (a p-2)*(a p/4) ∧ (Q i (p-1)).Coprime (a p-1) := by
  have hx := above hp.one_lt
  have h₁ := prime_step (prime_iff.mpr hp) (by omega)
  have h₂ := divides (Nat.mul_dvd_mul hi (Nat.dvd_refl (p-1)))
  rw [←quot i,← Nat.pow_two_sub_pow_two,one_pow,he,show a (p-1)=a p-1 by omega] at h₂
  have h₃ : Z=a p/4*(a p-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
    have := s.even
    rw [hz,←Nat.mul_assoc,show 4*(a p/4)=a p by omega]
  rw [h₃,←Nat.mul_assoc] at h₂
  have h₄ := Nat.dvd_of_mul_dvd_mul_right (show 0<a p-1 by omega) h₂
  have h₅ : (a p-2).Coprime (a p-1) := by
    rw [show a p-2=a p-1-1 by omega]
    exact (cop_prev (by omega : 1<a p-1)).symm
  have h₆ := (cop_prev (by omega : 1<a p)).of_dvd_left
    (show a p/4 ∣ a p by exact ⟨4,by have := s.even;omega⟩)
  exact ⟨h₄,(h₅.mul_left h₆).of_dvd_left h₄⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.SmallCube.retain
#print axioms A211384Rounding.PowerLoss.SmallCube.cancel
