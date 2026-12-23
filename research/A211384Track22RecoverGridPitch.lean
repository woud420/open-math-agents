import A211384Track22RecoverNarrowLast

/-!
# Exact binary modulus after adjoining a prime with doubling quotient three
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem paired_pitch_dvd (hp : 1 < p) (hr : 1 < r) (hq : 0 < q) :
    residual (Q p q) (Q r q) ∣ K p (r*q) := by
  apply (residual_spec (q_pos (by omega : 0 < p) hq)).mpr
  apply Nat.dvd_of_mul_dvd_mul_right (positive hq)
  rw [quot,Nat.mul_assoc,quot,pitch hp (Nat.mul_pos (by omega) hq),
    Nat.mul_left_comm]
  exact in_modulus hr (Nat.mul_pos (by omega) hq)

theorem paired_pitch (hp : IsPrime p) (hr : IsPrime r) (hq : IsPrime q)
    (hl : Q p r ∣ Q p q) (hc : Nat.Coprime (Q p r) (a r)) :
    K p (r*q) = residual (Q p q) (Q r q) := by
  have hu := hp.large
  have hv := hr.large
  have hw := hq.large
  have hq' : 0 < q := by omega
  have hr' : 0 < r := by omega
  apply Nat.dvd_antisymm _ (paired_pitch_dvd hu hv hq')
  by_contra he
  obtain ⟨s,t,hs,_,ht,hh⟩ := factor_missing hp (Nat.mul_pos hr' hq') he
  rcases prime_two_factors hs hr hq ⟨t,ht⟩ with h|h
  · subst s
    rw [← Nat.mul_left_cancel hr' ht] at hh
    exact hh (Nat.dvd_refl _)
  subst s
  rw [Nat.mul_comm r q] at ht
  rw [← Nat.mul_left_cancel hq' ht] at hh
  apply hh
  apply (residual_spec (q_pos (by omega) hr')).mpr
  apply hc.dvd_of_dvd_mul_right
  rw [Nat.mul_assoc,quot,Nat.mul_comm q r,←quot r q,←Nat.mul_assoc]
  have hd := (residual_spec (v := Q r q) (q_pos (by omega : 0 < p) hq')).mp (Nat.dvd_refl _)
  exact (hl.trans hd).trans (Nat.dvd_mul_right ..)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.paired_pitch_dvd
#print axioms A211384Rounding.LastFall.paired_pitch
