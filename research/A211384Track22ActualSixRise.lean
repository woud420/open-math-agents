import A211384Track22ActualSixPrevious

/-!
# Residues of the small remainder at an exceptional preceding quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.six_residue (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hr : a (3*z-1)+4*a z=a (3*z)+r) :
    r % 3 = 1 := by
  have hz' := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hk := divides hz'
  have h₀ := divides (show 2 ∣ 3*z-1 by omega)
  have h₁ := divides (Nat.dvd_mul_right 2 z)
  have h₂ := (h.six_extra hp hz hu).2.2.2
  rw [show a 2=3 by decide] at hk h₀ h₁
  have h₃ := prime_step (prime_iff.mpr hp) (by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_residue
