import A211384Track22ActualSixHalfFlat

/-!
# Testing the earlier midpoint with only the smaller quotient and modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.half_force (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hc : ¬ s.Prime)
    (hk : 2*Q 2 z < 2*Q 2 (s-1) + a (z-1))
    (hm : (Q 2 (s-1)-1)*modulus s + a (z-1) < a (s-1)+2*Q 2 z) :
    Earlier n := by
  by_contra he
  have hw := (h.six_half_span hp hz hu hf hs).1
  rcases h.half_split hp hz hu hf hs he hc with ⟨hh,hl,_⟩|⟨hh,hl⟩
  · omega
  have := Nat.mul_le_mul_right (modulus s) (by omega : Q 2 s ≤ Q 2 (s-1)-1)
  omega

theorem FirstTilt.half_force_early (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hc : ¬ s.Prime)
    (hk : 2*Q 2 z < 2*Q 2 (s-1) + a (z-1))
    (hm : (Q 2 (s-1)-1)*modulus s ≤ a (s-1)) :
    Earlier n := by
  have hw := (h.six_minimal_band hp hz hu hf).2.2
  exact h.half_force hp hz hu hf hs hc hk (by omega)

theorem FirstTilt.half_earlier_residual (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hc : ¬ s.Prime)
    (hk : ¬ Q 2 (s-1) ∣ (2*Q 2 z-a (z-1)))
    (hm : (Q 2 (s-1)-1)*modulus s + a (z-1) < a (s-1)+2*Q 2 z) :
    Earlier n := by
  by_contra he
  have hw := (h.six_half_span hp hz hu hf hs).1
  rcases h.half_split hp hz hu hf hs he hc with ⟨hh,_,hl⟩|⟨hh,hl⟩
  · exact hk (by rw [←hh,show 2*Q 2 z-a (z-1)=stepTwo s by omega];exact hl)
  have := Nat.mul_le_mul_right (modulus s) (by omega : Q 2 s ≤ Q 2 (s-1)-1)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_force
#print axioms A211384Rounding.LastFall.FirstTilt.half_force_early
#print axioms A211384Rounding.LastFall.FirstTilt.half_earlier_residual
