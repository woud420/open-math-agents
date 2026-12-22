import A211384Track22FinitePowerProductFinal

/-!
# Pairwise coprimality at excess one

The three numbers X, X−1 and the square multiplier B are
pairwise coprime. In addition B is one modulo four.
-/

namespace A211384Rounding.PowerLoss

variable {p h x y z : ℕ}

theorem SmallCube.multiplier (s : SmallCube p h x y z) (hx : 1 < a p) :
    Q p p%4=1 ∧ Nat.Coprime (Q p p) (a p) ∧
    Nat.Coprime (Q p p) (a p-1) := by
  have h := s.square
  obtain ⟨k,hk⟩ := s.even
  have h₁ : Q p p+3*(4*k)=4*(16*k^2)+1 := by
    rw [hk,mul_pow] at h
    omega
  have h₂ : Nat.Coprime (Q p p) (a p) := by
    have hd₁ := Nat.gcd_dvd_left (Q p p) (a p)
    have hd₂ := Nat.gcd_dvd_right (Q p p) (a p)
    have h₃ := Nat.dvd_add (dvd_mul_of_dvd_right hd₁ 4) (dvd_mul_of_dvd_right hd₂ 3)
    rw [h] at h₃
    have hh := (Nat.dvd_add_iff_right (dvd_pow hd₂ (show 2 ≠ 0 by decide))).mpr h₃
    have h₄ : Nat.Coprime (Q p p) 4 := by
      rw [show 4=2^2 by decide]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ Q p p)).symm.pow_right _
    exact Nat.eq_one_of_dvd_coprimes h₄ hd₁ hh
  have h₃ : Nat.Coprime (Q p p) (a p-1) := by
    have hd₁ := Nat.gcd_dvd_left (Q p p) (a p-1)
    have hd₂ := Nat.gcd_dvd_right (Q p p) (a p-1)
    have h₄ := s.odd
    have h₅ := s.even
    have ha : a p ≡ 1 [MOD Nat.gcd (Q p p) (a p-1)] :=
      (Nat.modEq_iff_dvd' hx.le).mpr hd₂ |>.symm
    have hb := ((Nat.modEq_zero_iff_dvd.mpr hd₁).mul_left 4).add (ha.mul_left 3)
    rw [h,Nat.mul_zero,Nat.mul_one,Nat.zero_add] at hb
    have hc := (ha.pow 2).add_right 4
    have hd := (Nat.modEq_iff_dvd' (by decide : 3 ≤ 1^2+4)).mp (hb.symm.trans hc)
    have h₆ := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ Q p p)
    exact Nat.eq_one_of_dvd_coprimes h₆ hd hd₁
  exact ⟨by omega,h₂,h₃⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.SmallCube.multiplier
