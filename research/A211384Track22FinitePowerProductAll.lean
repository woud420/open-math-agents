import A211384Track22FinitePowerProductSecond

/-!
# The first two positive excesses

Because 3 divides X−1 the residue at the square rules out h=2
for any odd prime cube with a unit step. No minimality or
cyclotomic condition is needed.
-/

namespace A211384Rounding.PowerLoss

variable {p h J X B L Z : ℕ}

theorem cube_no_two (hp : p.Prime) (hl : 3 ≤ p)
    (ht : Q p (p^2) = a p+h)
    (hu : a (p^3) = a (p^3-1)+1) : ¬3 ∣ h+1 := by
  have hd := divides (orbit_even_pred (prime_iff.mpr hp) hl)
  rw [show a 2=3 by decide] at hd
  have hx := prime_step (prime_iff.mpr hp) hl
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  have he := (power_residue hp hl hu hJ).of_dvd
    (show 3 ∣ a p-1 by omega)
  intro h₁
  rw [ht] at he
  have h₂ : 3 ∣ a p+h := by omega
  have h₃ := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h₂ J)).symm.trans he
  exact (by decide : ¬ (0 : ℕ) ≡ 1 [MOD 3]) h₃

theorem one_prices (hx : 7 ≤ X)
    (he : J=1*(Z-B)+1) (hB : B=J+(X-1)*L)
    (ht : Z-B=1+(1+1)*L)
    (hs : (X-1)*(Z-B)+1=(1+1)*B) :
    X=4*(L+1) ∧ 2*J=X ∧ 4*Z=X*(X-1) ∧ 4*B+3*X=X^2+4 := by
  rw [ht,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (X-1)] at hs
  rw [Nat.one_mul] at he
  have h₁ : X=4*(L+1) := by omega
  have h₂ : Z=B+1+2*L := by omega
  have h₃ : X-1=4*L+3 := by omega
  have h₄ : J=2*L+2 := by omega
  refine ⟨h₁,by omega,?_,?_⟩
  · rw [h₂,hB,h₄,h₃,h₁];ring
  · rw [hB,h₄,h₃,h₁];ring

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_no_two
#print axioms A211384Rounding.PowerLoss.one_prices
