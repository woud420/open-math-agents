import A211384Track22RecoverTriRate

/-!
# Removing the auxiliary index conditions up to two thirds of the prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem tri_indices (hz : 20 ≤ z) (hu : 3*z < 2*q) :
    z < (2*q+2)/3 ∧ (2*q+2)/3 ≤ q ∧ 2*q ≤ 3*((2*q+2)/3) ∧
    2 < z/2 ∧ 2*(z/2) ≤ z ∧ ((2*q+2)/3)*(2*z) < (3*q+1)*(z/2) := by
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  have hh := Nat.mul_le_mul_right z (show 3*((2*q+2)/3) ≤ 2*q+2 by omega)
  have hs := Nat.mul_le_mul_left (3*q+1) (show z ≤ 2*(z/2)+1 by omega)
  have ht := Nat.mul_le_mul_left q (show 20 ≤ z by omega)
  have hv := Nat.mul_le_mul_right z (by omega : 30 ≤ q)
  nlinarith only [hh,hs,ht,hv,hz]

theorem FirstTie.tri_gain (h : FirstTie n z (2*z) (3*q))
    (hz : 8838 ≤ z) (hu : 3*z < 2*q) :
    724*Q 2 q < Q 3 q := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := tri_indices (by omega : 20 ≤ z) hu
  have hn := h.binary.1
  have hs := h.tri_thin h₁ h₂ h₃ h₄ h₅ h₆
  have hc := double_record
  have hg := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473)
    (by omega : 3*1473 ≤ z/2) (by omega)
  have hw := (Nat.mul_le_mul_right ((Q 2 q)^2) (by omega : 724^2 ≤ Q 2 (z/2))).trans_lt hs
  rw [←Nat.mul_pow] at hw
  exact lt_of_not_ge (fun he => hw.not_ge (Nat.pow_le_pow_left he _))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.tri_indices
#print axioms A211384Rounding.LastFall.FirstTie.tri_gain
