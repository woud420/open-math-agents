import A211384Track22ActualSixHalfLevel

/-!
# Power of two constraints forced by a prime midpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.half_prime_restriction (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hr : 2*r=z-1) (hi : s.Prime) :
    4 ∣ Q 2 r ∧ 16 ∣ a (z-1) ∧ 12 ∣ Q 2 (s-1) := by
  have hj := prime_step (prime_iff.mpr hi) (by omega : 3 ≤ s)
  obtain ⟨he,ht⟩ := h.half_unit hp hz hu hf hs hj
  have hb : 12 ∣ Q 2 (s-1) := by
    rw [←he,ht]
    exact (h.six_half_span hp hz hu hf hs).2.1
  have hy := (h.six_minimal_band hp hz hu hf).1
  have hw : 4 ∣ a (s-1) := by
    have hw' := divides (by omega : 3 ∣ s-1)
    rwa [show a 3 = 4 by decide] at hw'
  have hk := h.half_unit_product hp hz hu hf hs hj
  have hd := Nat.mul_dvd_mul (show 4 ∣ Q 2 (s-1) by omega)
    (show 4 ∣ a (s-1)-a (z-1) by omega)
  rw [hk] at hd
  have ho : ¬2 ∣ a (z-1)-3 := by
    have := (h.six_minimal_band hp hz hu hf).2.1
    omega
  have hg := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 4
  exact ⟨(h.half_odd_residue hp hz hu hf hs hr).2 2 (by change 4 ∣ _;omega),
    hg.dvd_of_dvd_mul_right hd,hb⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_prime_restriction
