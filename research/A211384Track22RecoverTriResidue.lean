import A211384Track22RecoverTriDirect

/-!
# Three divides the final tripling quotient at a strict loss from a prime base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_cut (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 4*z ≤ 3*q) :
    Q 2 (3*q-1) - Q 2 (3*q) ≤ 3 ∧ Q 2 z - Q 2 (3*q) ≤ 2 := by
  have he := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hm : modulus (3*q) ≤ 4*a q := semi_mod threePrime (prime_iff.mpr hp)
  have hh := h.tri_all hp hz hu hm
  omega

theorem FirstTie.tri_three (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 4*z ≤ 3*q)
    (hl : 3 ∣ Q 2 z) (hd : Q 2 (3*q) < Q 2 z) :
    ¬3 ∣ Q 2 (3*q) ∧ 3 ∣ Q 3 q ∧ 3 ∣ a (3*q)-a (3*q-1) := by
  have he := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hh := (h.tri_cut hp hz hu).2
  have ha : ¬ 3 ∣ Q 2 (3*q) := by omega
  have hf := (odd_prime_binary hp (by omega)).2
  have hg := (hf.trans (Nat.dvd_mul_left _ (Q 3 (2*q))))
  rw [←switch_products 2 3 q hp.pos] at hg
  have hv := (Nat.prime_three.dvd_mul.mp hg).resolve_left ha
  refine ⟨ha,hv,Nat.dvd_sub ?_ ?_⟩
  · rw [←quot 3 q]
    exact hv.trans (Nat.dvd_mul_right ..)
  have hx := divides (show 2 ∣ 3*q-1 by omega)
  rwa [show a 2=3 by decide] at hx

theorem FirstTie.tri_twelve (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 4*z ≤ 3*q)
    (hl : z.Prime) (hd : Q 2 (3*q) < Q 2 z) :
    12 ∣ Q 3 q ∧ ¬2 ∣ a q ∧ Q 2 z < Q 3 q := by
  have hh := (h.tri_three hp hz hu (odd_prime_binary hl (by omega)).2 hd).2.1
  have he := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have ho : ¬2 ∣ a q := by
    intro ha
    have hm := Nat.mul_le_mul_right (a q) (half_price hp ha)
    rw [pitch (by decide) hp.pos] at hm
    have := h.tri_all hp hz hu hm
    omega
  have ha := divides (Nat.dvd_mul_right 3 q)
  rw [show a 3=4 by decide,←quot 3 q] at ha
  have hc : Nat.Coprime 4 (a q) := by
    rw [show 4=2^2 by decide,Nat.coprime_pow_left_iff (by decide),
      Nat.prime_two.coprime_iff_not_dvd]
    exact ho
  have hx := hc.dvd_of_dvd_mul_right ha
  have hj := (h.tri_direct hp hz hu).trans (PowerLoss.strict_index (by omega : 3*q-1 < 3*q))
  rw [←quot 3 q] at hj
  exact ⟨by omega,ho,Nat.lt_of_mul_lt_mul_right hj⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_cut
#print axioms A211384Rounding.LastFall.FirstTie.tri_three
#print axioms A211384Rounding.LastFall.FirstTie.tri_twelve
