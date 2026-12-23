import A211384Track22ActualSixHalfExtra

/-!
# Excluding new factors of two in the midpoint quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.half_odd_residue (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hr : 2*r=z-1) :
    ¬2 ∣ residual (Q 2 (s-1)) (Q 2 r) ∧
    ∀ k : ℕ, 2^k ∣ Q 2 (s-1) → 2^k ∣ Q 2 r := by
  have ht := (h.half_lower_ratio hp hz hu hf hs hr).2.1
  have hw := h.six_binary_bound hz
  have hd : Q 2 (s-1) ∣ (2*Q 2 z-3)*Q 2 r := ⟨Q 3 r,by rw [ht,Nat.mul_comm]⟩
  have hh := (residual_spec (q_pos (by decide : 0 < 2) (by omega : 0 < s-1))).mpr hd
  have ho : ¬ 2 ∣ 2*Q 2 z-3 := by omega
  refine ⟨fun he => ho (he.trans hh),?_⟩
  intro k hk
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left k).dvd_of_dvd_mul_left
    (hk.trans hd)

theorem FirstTilt.half_common (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hr : 2*r=z-1) (he : Q 2 s=Q 2 (s-1)) :
    Nat.gcd (residual (Q 2 (s-1)) (Q 2 r)) (a (z-1)) ∣ 3 := by
  have ht := (h.half_flat_divisor hp hz hu hf hs hr he).2
  have hk := Nat.dvd_trans (Nat.gcd_dvd_left _ (a (z-1))) ht
  have ha := Nat.gcd_dvd_right (residual (Q 2 (s-1)) (Q 2 r)) (a (z-1))
  have hh := (h.six_minimal_band hp hz hu hf).2.1
  have hl := Nat.dvd_sub ha hk
  rwa [show a (z-1)-(a (z-1)-3)=3 by omega] at hl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_odd_residue
#print axioms A211384Rounding.LastFall.FirstTilt.half_common
