import A211384Track22FinitePowerReturnSupport

/-!
# Starting the comparison at three

If a(3p) = 4a(p), the term at 3(p-1) is forced to be
4a(p-1), since it lies strictly above a(2p). The multiple
of three at 3p-1 forces a unit step.
-/

namespace A211384Rounding.PowerLoss

variable {p j x y r u v z k : ℕ}

theorem two_low (hp : p.Prime) (hl : 3 ≤ p) : 3*a p ≤ a (2*p) := by
  have hh := at_unit hp.one_lt (by decide : 1 < 2)
    (prime_step (prime_iff.mpr hp) hl)
  exact hh

theorem three_start (hp : p.Prime) (hl : 7 ≤ p) (he : a (3*p) = 4*a p) :
    a (3*p) = a (3*p-1)+1 := by
  have ha := prime_step (prime_iff.mpr hp) (by omega)
  have hh := above (show 1 < p-1 by omega)
  have h₁ := lt_of_le_of_lt (two_low hp (by omega))
    (strict_index (show 2*p < 3*(p-1) by omega))
  have h₂ := gap (show 3*(p-1) ≤ 3*p-1 by omega)
  have h₃ := strict_index (show 3*p-1 < 3*p by omega)
  obtain ⟨k,hk⟩ := divides (Nat.dvd_mul_left (p-1) 3)
  have h₄ : 3 < k := Nat.lt_of_mul_lt_mul_left
    (show a (p-1)*3 < a (p-1)*k by omega)
  have h₅ := Nat.mul_le_mul_left (a (p-1)) h₄
  have hd := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have h₆ := divides hd
  have h₇ := divides (show 2 ∣ 3*p-1 by omega)
  rw [show a 2 = 3 by decide] at h₆ h₇
  omega

theorem prime_three_ratio (hp : p.Prime) (hl : 7 ≤ p) (hx : (a p).Prime)
    (hn : ¬Earlier (p^2)) : 1 < scaleRatio p 3 := by
  have h₀ := scale_pos hx (by decide : 0 < 3) (by omega)
  by_contra! h
  have h₁ := scale_eq hx (by decide : 0 < 3) (by omega)
  rw [show scaleRatio p 3 = 1 by omega,Nat.one_mul,show a 3 = 4 by decide] at h₁
  have h₂ := quot 3 p
  rw [← h₁] at h₂
  have hv : 3*p < p^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
  apply hn
  refine ⟨3*p,hv,by omega,Nat.not_prime_mul (by decide) hp.ne_one,by omega,by omega,?_⟩
  simpa only [a_eq] using three_start hp hl h₂.symm

theorem exact_return (hp : p.Prime) (hl : 7 ≤ p) (hx : (a p).Prime)
    (he : a (p^2) = a p^2) (hn : ¬Earlier (p^2)) :
    ∃ j, FirstReturn p j ∧ j ≤ p-1 := by
  have ha := prime_step (prime_iff.mpr hp) (by omega)
  have h₁ : (a p).Coprime (a (p-1)) := by
    rw [ha]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have h₂ := prev_exact hp (by omega) hp.pos h₁ (by rw [← sq,he,sq])
  have h₃ := scale_eq hx (show 0 < p-1 by omega) (by omega)
  have h₄ : Q (p-1) p = a (p-1) := Nat.eq_of_mul_eq_mul_right (positive hp.pos)
    (by rw [quot,h₂])
  rw [h₄] at h₃
  exact first_return hx (prime_three_ratio hp hl hx hn) (by omega) (by omega)
    (Nat.eq_of_mul_eq_mul_right (positive (by omega : 0 < p-1)) (by rwa [Nat.one_mul]))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.three_start
#print axioms A211384Rounding.PowerLoss.exact_return
