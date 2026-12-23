import A211384Track22RecoverRimMult

/-!
# Congruences at the two single steps and the following even index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem close_div (he : 2 ∣ z) (hc : CloseSteps z) :
    3 ∣ nextJump z+1 ∧ 6 ∣ a (2*z) ∧ 12 ∣ a (3*z) := by
  have h₀ : 6 ∣ a (2*z) := by
    rw [show 6 = a 4 by decide]
    exact divides (by omega)
  have h₁ : 12 ∣ a (3*z) := by
    rw [show 12 = a 6 by decide]
    exact divides (by omega)
  have h₂ : 3 ∣ a (3*z+2) := by
    change a 2 ∣ a (3*z+2)
    exact divides (by omega)
  have h₃ := PowerLoss.strict_index (show 3*z+1 < 3*z+2 by omega)
  have := hc.2
  unfold nextJump
  exact ⟨by omega,h₀,h₁⟩

theorem close_six (he : 4 ∣ 3*z+2) (hc : CloseSteps z) : 6 ∣ nextJump z+1 := by
  have h₁ : 12 ∣ a (3*z) := by
    rw [show 12 = a 6 by decide]
    exact divides (by omega)
  have h₂ : 6 ∣ a (3*z+2) := by
    rw [show 6 = a 4 by decide]
    exact divides he
  have h₃ := PowerLoss.strict_index (show 3*z+1 < 3*z+2 by omega)
  have := hc.2
  unfold nextJump
  omega

theorem FirstTilt.close_scales (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (he : 2 ∣ z) :
    3 ∣ Q 2 z ∧ 4 ∣ Q 3 z ∧ 3 ∣ Q 3 z / Q 2 z+1 := by
  obtain ⟨hj,_,_⟩ := close_div he hc
  obtain ⟨_,h₂,h₃⟩ := h.close_edges hc
  have h₄ : 3 ∣ a (6*z+2) := by rw [show 3 = a 2 by decide]; exact divides (by omega)
  have h₅ : 4 ∣ a (6*z+3) := by rw [show 4 = a 3 by decide]; exact divides (by omega)
  have h₆ : 12 ∣ a (6*z) := by rw [show 12 = a 6 by decide];exact divides (Nat.dvd_mul_right ..)
  rw [←(h.close_remainder hc).1]
  exact ⟨by omega,by omega,hj⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.close_div
#print axioms A211384Rounding.LastFall.close_six
#print axioms A211384Rounding.LastFall.FirstTilt.close_scales
