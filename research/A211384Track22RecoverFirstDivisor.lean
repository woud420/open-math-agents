import A211384Track22RecoverFirstStrict

/-!
# Divisibility forces a quadratic separation at the previous base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem near_separation (h₁ : b+3 ≤ u) (h₂ : b < c) (h₃ : c ≤ u+1)
    (hf : f+3=2*u) (he : c*f=s*b) :
    b ∣ (c-b)*(2*(u-b)-3) ∧ b ≤ (u-b+1)*(2*(u-b)-3) := by
  have hh : b ∣ (c-b)*f := by
    rw [Nat.sub_mul,he]
    exact Nat.dvd_sub (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  have hd : b ∣ (c-b)*(2*(u-b)-3) := by
    rw [show 2*(u-b)-3=f-2*b by omega,Nat.mul_sub]
    exact Nat.dvd_sub hh ((Nat.dvd_mul_left _ 2).trans (Nat.dvd_mul_left ..))
  exact ⟨hd,(Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd).trans
    (Nat.mul_le_mul_right _ (by omega))⟩

theorem near_square (h₁ : b+3 ≤ u) (h₂ : b < c) (h₃ : c ≤ u+1)
    (hf : f+3=2*u) (he : c*f=s*b) :
    u+3 ≤ 2*((u-b)^2) := by
  have hh := (near_separation h₁ h₂ h₃ hf he).2
  have ha : 2*((u-b)^2)=(u-b+1)*(2*(u-b)-3)+(u-b)+3 := by
    have := Nat.sub_add_cancel (show 3 ≤ 2*(u-b) by omega)
    nlinarith only [this,congrArg (fun m => (u-b+1)*m) this]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.near_separation
#print axioms A211384Rounding.LastFall.near_square
