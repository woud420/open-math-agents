import A211384Track22ActualSixHalfBound

/-!
# Greedy rounding at four times a prime midpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem half_square_pitch (hi : s.Prime) (he : ¬2 ∣ Q 2 (2*s)) :
    K 2 (2*s) = 1 := by
  have hp := prime_iff.mpr hi
  have hu := hi.pos
  have hh : K 2 (2*s) ∣ 2 := by
    by_contra h'
    obtain ⟨r,x,hr,ho,hx,ht⟩ := factor_missing twoPrime (by omega : 0 < 2*s) h'
    have hf := (hr.coprime_of_not_dvd (fun hv =>
      ho ((twoPrime.factors r hv).resolve_left (by have := hr.large;omega)))).dvd_of_dvd_mul_left
      (show r ∣ 2*s from ⟨_,hx⟩)
    have he' := (hp.factors _ hf).resolve_left (by have := hr.large;omega)
    subst r
    rw [Nat.mul_comm 2 s] at hx
    have hw := Nat.mul_left_cancel hu hx
    subst x
    exact ht (Nat.dvd_trans (residual_dvd ..) (by decide : Q 2 2 ∣ 2))
  rcases (Nat.dvd_prime Nat.prime_two).mp hh with h|h
  · exact h
  have := hi.two_le
  have hd := pitch_dvd (by decide : 1 < 2) (by omega : 3 ≤ 2*s)
  rw [h] at hd
  exact (he hd).elim

theorem FirstTilt.half_fourth (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hs : 2*s=3*z-1) (hi : s.Prime) :
    K 2 (3*z-1) = 1 ∧ Q 2 z * a (3*z-1) ≤ a (n-3) := by
  have he := (h.six_extra hp hz hu).1
  have hv := (h.six_even hp hz hu).1
  have hh := half_square_pitch hi (by rw [hs]; omega)
  rw [hs] at hh
  have hn := h.six_eq
  refine ⟨hh,?_⟩
  rw [show n-3=2*(3*z-1)-1 by omega]
  exact recover_floor (by decide) (by omega) (by rw [hh];exact one_dvd _) hu

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.half_square_pitch
#print axioms A211384Rounding.LastFall.FirstTilt.half_fourth
