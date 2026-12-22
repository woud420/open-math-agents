import A211384Track22FinitePowerProductPower

/-!
# Congruences on both sides of a square inside a cube

They use only the unit step at the cube and divisibility
of sequence values. No hypothesis on the prime factors
of the values is needed.
-/

namespace A211384Rounding.PowerLoss

variable {p k J d h : ℕ}

theorem power_residue (hp : p.Prime) (hl : 3 ≤ p)
    (hu : a (p^(k+1)) = a (p^(k+1)-1)+1)
    (hj : a (p^k) = a (p^k-1)+J) :
    Q p (p^k)*J ≡ 1 [MOD a p-1] := by
  have h₁ : a p-1 ∣ a (p^k-1) := by
    rw [prime_step (prime_iff.mpr hp) hl,Nat.add_sub_cancel]
    exact divides (prime_power_minus hp.one_lt k)
  have h₂ : a p-1 ∣ a (p^(k+1)-1) := by
    rw [prime_step (prime_iff.mpr hp) hl,Nat.add_sub_cancel]
    exact divides (prime_power_minus hp.one_lt (k+1))
  have h₃ : a (p^k) ≡ J [MOD a p-1] := by
    simpa only [zero_add,←hj] using (Nat.modEq_zero_iff_dvd.mpr h₁).add_right J
  have h₄ : a (p^(k+1)) ≡ 1 [MOD a p-1] := by
    simpa only [zero_add,←hu] using (Nat.modEq_zero_iff_dvd.mpr h₂).add_right 1
  have h₅ := h₃.mul_left (Q p (p^k))
  rw [quot,←pow_succ'] at h₅
  exact h₅.symm.trans h₄

theorem power_left (hp : p.Prime) (hl : 3 ≤ p) (hk : 2 ≤ k)
    (hu : a (p^(k+1)) = a (p^(k+1)-1)+1)
    (hj : a (p^k) = a (p^k-1)+J) :
    ∃ d, Q p (p^k-1)=a p+d ∧ a p ∣ d*J ∧
      (a p+d)*(a (p^k)-J) < Q p (p^k)*a (p^k) := by
  have hz := power_index hp.one_lt hk
  have hc := power_coprime hp hu (show k ≤ k+1 by omega)
  have h₁ := before_product hp hl hz hc
  rw [←quot] at h₁
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_right h₁ (positive (by omega)))
  have h₂ := divides (dvd_pow_self p (show k ≠ 0 by omega))
  have h₃ := divides (Nat.dvd_mul_right p (p^k-1))
  rw [←quot] at h₃
  have h₄ := Nat.dvd_sub (dvd_mul_of_dvd_right h₂ (Q p (p^k-1))) h₃
  rw [←Nat.mul_sub,show a (p^k)-a (p^k-1)=J by omega,hd,Nat.add_mul] at h₄
  refine ⟨d,hd,(Nat.dvd_add_iff_right (Nat.dvd_mul_right (a p) J)).mpr h₄,?_⟩
  rw [←hd,show a (p^k)-J=a (p^k-1) by omega,quot,quot]
  exact strict_index (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.power_left
