import A211384Track22InterpExtraUniform
import A211384Track22StepLossPrice

/-!
# Recovering the endpoint with the one-sided loss inequality
-/
namespace A211384Rounding

variable {p q z x r s b c d u v k : Nat}

theorem Peak.interp_extra_loss (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    Q p z*a (z-1) ≤ Q p (q*z)*a z := by
  have hh := h.step_strict (by omega) (by omega) hs hf
  by_cases hv : Q p z ≤ 2*Q p (q*z)
  · apply Nat.le_trans (Nat.mul_le_mul_right _ hv)
    rw [Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hh)
  have hi := h.loss_price hz hs hf (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (by omega : Q p z≤4*(Q p z-Q p (q*z)))
    (by omega : a (z-1)≤a (z-1)+2)) (Nat.le_of_lt hi)

theorem interp_extra_convert (hb : k^3*b^6≤u) (hc : c^3≤d^3*u*b^3)
    (hl : u*d≤v*c) (hc' : 0<c) :
    k*c≤v*d := by
  have ht := Nat.pow_le_pow_left hc 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at ht
  have hh := Nat.mul_le_mul_left (k^3) ht
  have ha := Nat.mul_le_mul_right (d^6*u^2) hb
  have hi : (k*c^2)^3≤(u*d^2)^3 := by
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.pow_succ u 2]
    simp only [Nat.reduceMul] at hh ⊢
    exact Nat.le_trans hh (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl))))
  have he : k*c^2≤u*d^2 := Nat.le_of_not_lt fun hg=>
    Nat.not_le_of_lt (Nat.pow_lt_pow_left hg (by decide : 3≠0)) hi
  apply Nat.le_of_mul_le_mul_right _ hc'
  rw [Nat.pow_two,Nat.pow_two,←Nat.mul_assoc,←Nat.mul_assoc] at he
  rw [Nat.mul_right_comm v]
  exact Nat.le_trans he (Nat.mul_le_mul_right _ hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.interp_extra_loss
#print axioms A211384Rounding.interp_extra_convert
