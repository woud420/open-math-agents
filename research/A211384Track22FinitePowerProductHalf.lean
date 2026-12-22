import A211384Track22FinitePowerProductParity

/-!
# The preceding jump at excess one

If a(p^(k+1)) is a unit step and h=1, the jump at p^k
is X/2 modulo X−1. This applies without
a minimum assumption and with no condition on Φ.
-/

namespace A211384Rounding.PowerLoss

variable {p k J : ℕ}

theorem power_half_jump (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^k)=a p+1)
    (hu : a (p^(k+1))=a (p^(k+1)-1)+1)
    (hj : a (p^k)=a (p^k-1)+J) :
    ∃ b, 2*J=a p+2*b*(a p-1) := by
  have hx := above hp.one_lt
  have h₁ := (power_odd_excess hp hl ht (by decide) hu).1
  have h₂ := power_residue hp (by omega) hu hj
  rw [ht] at h₂
  have h₃ : a p+1 ≡ 2 [MOD a p-1] := by
    rw [show a p+1=a p-1+2 by omega]
    simp [Nat.ModEq]
  have h₄ := (h₃.mul_right J).symm.trans h₂
  have h₅ := strict_index (show p^k-1<p^k by have := Nat.pow_pos hp.pos (n:=k);omega)
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*J)).mp h₄.symm
  have h₆ : ¬2 ∣ d := by
    intro H
    have := dvd_mul_of_dvd_right H (a p-1)
    omega
  obtain ⟨b,hb⟩ := (show 2 ∣ d-1 by omega)
  refine ⟨b,?_⟩
  rw [show d=2*b+1 by omega,Nat.mul_succ,Nat.mul_comm (a p-1)] at hd
  omega

theorem cube_half_jump (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2)=a p+1)
    (hu : a (p^3)=a (p^3-1)+1) :
    2*(a (p^2)-a (p^2-1)) = a p := by
  obtain ⟨b,hb⟩ := power_half_jump hp hl ht hu
    (Nat.add_sub_of_le (term_mono (Nat.sub_le (p^2) 1))).symm
  have h₁ := (square_bounds hp (by omega)).2
  have h₂ := above hp.one_lt
  by_cases h : b=0
  · rw [h,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at hb;exact hb
  have := Nat.mul_le_mul_right (a p-1) (by omega : 2≤2*b)
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_half_jump
