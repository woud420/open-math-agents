import A211384Track22FinitePowerProductRoot

/-!
# First exceptions above a square

At a first unit step above a square with minimum last multiplier,
the preceding jump is 1 modulo X−1 and at least X.
The geometric sum has a strictly larger jump, without a bound
on a(p^k) or on its prime divisors.
-/

namespace A211384Rounding.PowerLoss

variable {p m k z T H D J : ℕ}

theorem power_jump_residue (hp : p.Prime) (hl : 3 ≤ p)
    (hz : 1 < z) (ht : p-1 ∣ z-1) (hh : a (p*z) = a p*a z)
    (hu : a (p*z)=a (p*z-1)+1) (hj : a z = a (z-1)+J) :
    a p-1 ∣ J-1 := by
  have h₁ : p-1 ∣ p*z-1 := by
    rw [show p*z-1 = (p-1)*z + (z-1) by
      rw [Nat.sub_mul,Nat.one_mul];have := Nat.le_mul_of_pos_left z hp.pos;omega]
    exact Nat.dvd_add (Nat.dvd_mul_right ..) ht
  have h₂ := divides h₁
  have h₃ := divides ht
  have h₄ := prime_step (prime_iff.mpr hp) hl
  have h₅ := strict_index (show z-1<z by omega)
  have h₆ := Nat.dvd_sub h₂ (Nat.dvd_add (Nat.dvd_mul_right (a (p-1)) (a z)) h₃)
  rw [h₄,Nat.add_mul,Nat.one_mul] at hh
  rw [h₄,Nat.add_sub_cancel,← show a (p*z-1)-(a (p-1)*a z+a (z-1))=J-1 by omega]
  exact h₆

theorem power_minimum (hp : p.Prime) (hl : 7 ≤ p) (hk : 2 ≤ k)
    (hu : a (p^(k+1)) = a (p^(k+1)-1)+1)
    (hn : ¬Earlier (p^(k+1))) (hx : a (p^(k+1)) = a p*a (p^k))
    (ht : (p-1)*T=p^k-1) (hh : H=p*T+1)
    (hj : a (p^k)=a (p^k-1)+J) (hd : a H=a (p*T)+D) :
    Q p (p^k-1) = a p ∧ a p-1 ∣ J-1 ∧ a p ≤ J ∧ J < D ∧ ¬H.Prime ∧ J < modulus H := by
  have hz := power_index hp.one_lt hk
  have hc := power_coprime hp hu (show k ≤ k+1 by omega)
  have hw := (unit_power_gap hp (by omega) hu (by omega : 1 ≤ k)
    (by omega)).resolve_right (by omega)
  have h₀ := Nat.pow_le_pow_left hl 2
  have h₁ := Nat.pow_le_pow_right hp.pos hk
  have h₂ := strict_index (show p^k-1<p^k by omega)
  have h₃ : 1 < J := by
    by_contra! h
    apply hn
    refine ⟨p^k,Nat.pow_lt_pow_right hp.one_lt (by omega),by omega,
      Nat.Prime.not_prime_pow (by omega),by omega,by omega,?_⟩
    rw [←a_eq,←a_eq];omega
  rw [pow_succ' p k] at hu hx
  have he := power_jump_residue hp (by omega) (by omega : 1 < p^k)
    (prime_power_minus hp.one_lt k) hx hu hj
  have h₄ := Nat.le_of_dvd (by omega : 0 < J-1) he
  exact ⟨(previous_exact hp (by omega) hz hc hx hw).1,he,by omega,
    geometric_raise hp (by omega) hz ht hh hu hx hc hw hj hd h₃⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.power_minimum
