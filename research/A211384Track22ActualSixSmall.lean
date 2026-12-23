import A211384Track22ActualSixPrime

/-!
# The smallest rise fixes both the remainder and a preceding two-step width
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.six_minimal_rise (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    a (3*z-1)+4*a z=a (3*z)+4 ∧
    a (3*z-1)-a (3*z-3)+a (z-1)=2*Q 2 z ∧
    a n-a (n-2)+4*Q 2 z=4*a (z-1) := by
  obtain ⟨hl,r,hm,hr,he,hs⟩ := h.six_short hp hz hu
  have hh := h.six_binary_bound hz
  have hv := (h.six_extra hp hz hu).2.1
  have h₀ := prime_step (prime_iff.mpr hp) (by omega)
  have ha := (h.six_forced_rise hp hz hu).2
  have hx : a z < 2*Q 2 z+5 := by omega
  have ht : r = 4 := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_left (Q 2 z+1) (show 10 ≤ r by omega)
    omega
  subst r
  have ht := quot 3 (z-1)
  rw [show 3*(z-1)=3*z-3 by omega] at ht
  have hi := gap (show 3*z-3 ≤ 3*z-1 by omega)
  refine ⟨he,?_,by omega⟩
  rw [←quot 3 z,h₀,Nat.mul_add (Q 3 z),Nat.mul_one,←hf,Nat.add_mul (Q 3 (z-1)) 3,ht] at he
  omega

theorem FirstTilt.six_minimal_band (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    12 ∣ a (z-1) ∧ Q 2 z+6 ≤ a (z-1) ∧ a (z-1)+12 ≤ 2*Q 2 z := by
  have hv := (h.six_extra hp hz hu).2.1
  have ht := (h.six_even hp hz hu).1
  have hh := divides (Nat.dvd_mul_right 3 (z-1))
  rw [show a 3=4 by decide,←quot] at hh
  have ho : Nat.Coprime 4 (Q 3 (z-1)) := by
    rw [Nat.coprime_comm,show 4=2^2 by decide,Nat.coprime_pow_right_iff (by decide),
      Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
    omega
  have hg := ho.dvd_of_dvd_mul_left hh
  have hx := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hk := divides hx
  have hl := divides (Nat.dvd_mul_right 2 z)
  rw [show a 2=3 by decide] at hk hl
  have ha := prime_step (prime_iff.mpr hp) (by omega)
  rw [←quot] at hl
  have hh' := (Nat.prime_three.dvd_mul.mp hl).resolve_right (show ¬3 ∣ a z by omega)
  have hm := (h.six_minimal_rise hp hz hu hf).2.1
  have hi := gap (by omega : 3*z-3 ≤ 3*z-1)
  have hs := (h.six_short hp hz hu).1
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_minimal_rise
#print axioms A211384Rounding.LastFall.FirstTilt.six_minimal_band
