import A211384Track22ActualSixRange

/-!
# The prime immediately before the double fixes the upper tripling quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem six_two_sandwich (hu : 24 ≤ u) (hy : u+6 ≤ y) (hs : 2*u ≤ s)
    (hf : (u-2) ≤ c) (ht : s*(c*y+1) < (2*u-2)*(u*(y+1))) :
    c < u ∧ s < 2*u+4 := by
  have hu' := Nat.sub_add_cancel (show 2 ≤ 2*u by omega)
  have hh : (2*u-2)*(u*(y+1))+2*(u*(y+1)) = 2*u*(u*(y+1)) := by
    rw [←Nat.add_mul,hu']
  have hw : 2*(u*(y+1)) + 2*u*(c*y+1) < 2*u*(u*(y+1)) := by
    have := (Nat.mul_le_mul_right (c*y+1) hs).trans_lt ht
    omega
  rw [←Nat.mul_assoc 2 u (y+1),←Nat.mul_add] at hw
  have h₁ := Nat.lt_of_mul_lt_mul_left hw
  rw [Nat.mul_add u, Nat.mul_one] at h₁
  constructor
  · by_contra! hc
    have := Nat.mul_le_mul_right y hc
    omega
  by_contra! hb
  have hm := (Nat.mul_le_mul_right _ hb).trans_lt ht
  have hk := Nat.mul_le_mul_right y (show u ≤ c+2 by omega)
  rw [Nat.add_mul] at hk
  have h₃ := Nat.mul_le_mul_left (2*u+4) hk
  rw [Nat.mul_add (2*u+4)] at h₃
  have h₈ := Nat.mul_le_mul_right (2*u-8) hy
  have h₉ : 2*u-8+8 = 2*u := by omega
  have h₁₀ := congrArg (· * (u+6)) h₉
  have h₁₁ := congrArg (· * y) h₉
  have h₁₃ := congrArg (· * u) h₉
  rw [Nat.add_mul (2*u-8), Nat.mul_comm (2*u-8) u, Nat.mul_assoc] at h₁₃
  have h₁₂ := (Nat.add_lt_add_left hm (2*(u*(y+1))))
  rw [Nat.add_comm _ ((2*u-2)*(u*(y+1))),hh] at h₁₂
  rw [Nat.mul_comm y (2*u-8)] at h₈
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm u 2,Nat.mul_comm u 6] at h₁₂ h₃ h₈ h₁₀ h₁₁
  omega

theorem six_prime_prev (hp : z.Prime) (hz : 150 ≤ z)
    (hi : (2*z-1).Prime) :
    a (2*z-1)=Q 2 (z-1)*a (z-1)+1 ∧ 4 ∣ Q 3 (2*z-1) := by
  have hh := prime_step (prime_iff.mpr hi) (by omega)
  rw [show 2*z-1-1=2*(z-1) by omega] at hh
  refine ⟨by rw [quot,hh],?_⟩
  have hg := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hk := divides (show 4 ∣ 2*(z-1) by omega)
  rw [show a 4=6 by decide] at hk
  have ho : Nat.Coprime 4 (a (2*z-1)) := by
    rw [Nat.coprime_comm,show 4=2^2 by decide,Nat.coprime_pow_right_iff (by decide),
      Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
    omega
  have hl := divides (Nat.dvd_mul_right 3 (2*z-1))
  rw [show a 3=4 by decide,←quot] at hl
  exact ho.dvd_of_dvd_mul_right hl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.six_two_sandwich
#print axioms A211384Rounding.LastFall.six_prime_prev
