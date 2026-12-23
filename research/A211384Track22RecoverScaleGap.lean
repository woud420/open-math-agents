import A211384Track22RecoverOptimalBound

/-!
# An integer margin for two simultaneous endpoint costs
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem scale_margin (ha : 4*b ≤ v) (hz : b < z) :
    (v+2)*(v+1)*b ≤ v^2*z := by
  have ht : (v+2)*(v+1)*b ≤ v^2*(b+1) := by
    by_cases hh : b=0
    · simp [hh]
    nlinarith only [Nat.mul_le_mul_right v ha,ha,
      Nat.mul_le_mul_left b (show 2 ≤ v by omega)]
  exact ht.trans (Nat.mul_le_mul_left _ hz)

theorem scale_charge (hb : 4*b ≤ v) (hz : b < z)
    (hd : 0 < d)
    (hc : w*d+e ≤ u)
    (he : (u-e)*x ≤ d*(u*v+e)) :
    (x+d)*(u*v+e)*(w*b) ≤ (u*v)^2*z := by
  have hh : w*d ≤ u-e := by omega
  have h₁ := (Nat.mul_le_mul_right x hh).trans he
  rw [Nat.mul_comm w d,Nat.mul_assoc d] at h₁
  have h₂ := Nat.le_of_mul_le_mul_left h₁ hd
  have h₃ : w*(x+d) ≤ u*(v+2) := by rw [Nat.mul_add,Nat.mul_add];omega
  have h₄ : u*v+e ≤ u*(v+1) := by rw [Nat.mul_add];omega
  calc
    _ = (w*(x+d))*(u*v+e)*b := by ring
    _ ≤ (u*(v+2))*(u*(v+1))*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₃ h₄)
    _ = u^2*((v+2)*(v+1)*b) := by ring
    _ ≤ u^2*(v^2*z) := Nat.mul_le_mul_left _ (scale_margin hb hz)
    _ = _ := by ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_margin
#print axioms A211384Rounding.LastFall.scale_charge
