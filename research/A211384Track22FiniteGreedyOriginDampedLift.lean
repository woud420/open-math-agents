import A211384Track22FiniteGreedyOriginDampedUpper

/-!
# A surviving lifted valuation forces an earlier multiplier outside the allowance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {B : Nat}

theorem origin_upper_modulus (hp : IsPrime p) (hq : IsPrime q) (hu : 0<u)
    (hp' : (a (p*u)).factorization t≤k)
    (hq' : (a (q*u)).factorization t≤k)
    (hh : ∀ j,0<j → j<u → j∣u → (a (q*p*j)).factorization t≤k) :
    (modulus (q*p*u)).factorization t≤k := by
  have hp₀ := Nat.zero_lt_of_lt hp.large
  have hq₀ := Nat.zero_lt_of_lt hq.large
  have h₀ := Nat.mul_pos (Nat.mul_pos hq₀ hp₀) hu
  apply origin_modulus_bound h₀
  intro i hi hl hd
  by_cases h : q∣i
  · obtain ⟨v,rfl⟩ := h
    rw [Nat.mul_assoc] at hd hl
    have hd' := Nat.dvd_of_mul_dvd_mul_left hq₀ hd
    by_cases he : p∣v
    · obtain ⟨j,rfl⟩ := he
      rw [←Nat.mul_assoc] at hi
      rw [←Nat.mul_assoc]
      exact hh j (Nat.pos_of_mul_pos_left hi)
        (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hl))
        (Nat.dvd_of_mul_dvd_mul_left hp₀ hd')
    have h₁ := (hp.coprime_of_not_dvd he).symm.dvd_of_dvd_mul_left hd'
    exact le_trans (joint_value_dvd (positive hi) (positive (Nat.mul_pos hq₀ hu))
      (divides (Nat.mul_dvd_mul_left _ h₁)) t) hq'
  rw [Nat.mul_assoc] at hd
  have h₁ := (hq.coprime_of_not_dvd h).symm.dvd_of_dvd_mul_left hd
  exact le_trans (joint_value_dvd (positive hi) (positive (Nat.mul_pos hp₀ hu))
    (divides h₁) t) hp'

theorem origin_upper_step (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<B)
    (hu : 0<u) (hd : u∣z)
    (hh : ∀ j, 0<j → j<u → j∣u → (originUpperScaled p q z B j).factorization t≤k)
    (hg : (originScaled p z B u).factorization t≤k)
    (he : k<(originUpperScaled p q z B u).factorization t) :
    B.factorization t<(multiplier (q*p*u)).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hx := Nat.mul_pos (Nat.mul_pos hq' hp') hu
  have hy := positive (Nat.mul_pos hq' hz)
  have hv : (modulus (q*p*u)).factorization t ≤
      k+(a (q*z)).factorization t+(u.log2+1)*B.factorization t := by
    apply origin_upper_modulus hp hq hu
    · rw [origin_scaled_value hp' hu hz hb] at hg
      have := joint_value_dvd (positive hz) hy (divides (Nat.dvd_mul_left ..)) t
      omega
    · have := joint_value_dvd (positive (Nat.mul_pos hq' hu)) hy
        (divides (Nat.mul_dvd_mul_left _ hd)) t
      omega
    intro j hj hl hd'
    have hw := hh j hj hl hd'
    rw [origin_upper_scaled_value hp' hq' hz hb hj (Nat.dvd_trans hd' hd)] at hw
    have : (j.log2+2)*B.factorization t≤(u.log2+1)*B.factorization t :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (tie_log_drop hj hl hd') 1)
    omega
  rw [origin_upper_scaled_value hp' hq' hz hb hu hd,←multiplier_eq hx,
    origin_value_mul (mul_pos_of_step hx) (modulus_pos _),
    show (u.log2+2)*B.factorization t=(u.log2+1)*B.factorization t+B.factorization t by ring] at he
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_upper_step
