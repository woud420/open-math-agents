import A211384Track22RecoverShoreJump

/-!
# An explicit linear threshold for the wide range
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem shore_range (hz : 6630 ≤ z) (hh : 7*z ≤ 3*q) : Shore z q := by
  unfold Shore
  have hh₁ : 193*z ≤ 1000*(q/12) := by omega
  have hh₂ : 7*z ≤ 3*q := by omega
  have hh₃ := Nat.mul_le_mul hh₁ hh₂
  nlinarith

theorem SlowLoss.shore_close (h : SlowLoss n z q) (he : ¬Shore z q) : 3*q < 7*z :=
  lt_of_not_ge (fun hh => he (shore_range h.high hh))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shore_range
#print axioms A211384Rounding.LastFall.SlowLoss.shore_close
