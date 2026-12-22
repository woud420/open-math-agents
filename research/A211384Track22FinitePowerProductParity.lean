import A211384Track22FinitePowerProductLock

/-!
# Unconditional exclusions for the last multiplier at every odd prime power

At a unit step at p^(k+1), if Q(p,p^k)=X+h, h+1 must be
coprime to X−1. Thus h cannot be two modulo three. An odd h
requires p≡11 mod 12 and odd exponent.
-/

namespace A211384Rounding.PowerLoss

variable {p h k : ℕ}

theorem power_excess_coprime (hp : p.Prime) (hl : 3 ≤ p)
    (ht : Q p (p^k)=a p+h)
    (hu : a (p^(k+1))=a (p^(k+1)-1)+1) :
    (h+1).Coprime (a p-1) ∧ ¬ 3 ∣ h+1 := by
  have hx := above hp.one_lt
  have hc : (Q p (p^k)).Coprime (a (p-1)) := by
    have ha := power_coprime hp hu (Nat.le_refl (k+1))
    rw [pow_succ',←quot] at ha
    exact ha.of_dvd_left (Nat.dvd_mul_right ..)
  have hd := divides (orbit_even_pred (prime_iff.mpr hp) hl)
  rw [show a 2=3 by decide] at hd
  rw [ht,prime_step (prime_iff.mpr hp) hl,show a (p-1)+1+h = h+1+a (p-1) by omega] at hc
  have he : (h+1).Coprime (a (p-1)) := Nat.coprime_add_self_left.mp hc
  rw [prime_step (prime_iff.mpr hp) hl,Nat.add_sub_cancel]
  exact ⟨he,Nat.prime_three.coprime_iff_not_dvd.mp (he.symm.of_dvd_left hd)⟩

theorem power_odd_excess (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^k)=a p+h) (hh : ¬2 ∣ h)
    (hu : a (p^(k+1))=a (p^(k+1)-1)+1) :
    2 ∣ a p ∧ p%12=11 ∧ ¬2 ∣ k+1 := by
  have hc := (power_excess_coprime hp (by omega) ht hu).1
  have h₁ := Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (by omega : 2 ∣ h+1))
  have h₂ := above hp.one_lt
  have h₃ : 2 ∣ a p := by omega
  refine ⟨h₃,(even_prime_value hp hl h₃).1,?_⟩
  intro hd
  have h₄ := divides (Nat.pow_sub_one_dvd_pow_sub_one p hd)
  have h₅ := divides (dvd_pow_self p (by omega : k+1 ≠ 0))
  have h₆ := (show 2 ∣ 216 by decide).trans ((twenty_four_prev hp hl).trans h₄)
  have h₇ := h₃.trans h₅
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.power_odd_excess
