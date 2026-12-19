import A211384Track22InterpExtraRelative

/-!
# An exact correction for the two mixed growth factors
-/
namespace A211384Rounding

variable {r s q x y n k u v a₀ a₁ a₂ a₃ b c : Nat}

def InterpGain (q r s x : Nat) :=
  G r s x * G r s (q*x)

def InterpBill (q r s x : Nat) :=
  H r s x * H r s (q*x)

theorem interp_extra_balance (hr : 1<r) (hs : 1<s) (hx : 1<x) :
    G r s x * a (r*(s*x)) = H r s x * (Q r x*a (s*x)) := by
  rw [←quot r (s*x),←delete_quot hr hs hx,←Nat.mul_assoc (G ..),
    ←Nat.mul_assoc (G ..),Nat.mul_comm (G ..) (deleted ..),
    G,deleted,residual_mul]
  ac_rfl

theorem interp_extra_balance_both (hr : 1<r) (hs : 1<s) (hx : 1<x) (hq : 0<q) :
    InterpGain q r s x * (a (r*(s*x))*a (q*(r*(s*x)))) =
    InterpBill q r s x * ((Q r x*a (s*x))*(Q r (q*x)*a (s*(q*x)))) := by
  have hh := Nat.le_mul_of_pos_left x hq
  rw [InterpGain,InterpBill,Nat.mul_left_comm q r,Nat.mul_left_comm q s,
    Nat.mul_mul_mul_comm,interp_extra_balance hr hs hx,
    interp_extra_balance hr hs (by omega),Nat.mul_mul_mul_comm]

theorem interp_extra_pay (hh : v * (a₀*a₁) = b*u)
    (h₁ : u^6*c≤(a₂*a₃)^6) (h₂ : (k*b)^6≤v^6*c)
    (ha : a₃≤y*a₁) (hv : 0<v) (hx : 0<a₁) : k*a₀≤y*a₂ := by
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right (u^6) h₂)
      (by rw [Nat.mul_assoc,Nat.mul_comm c];exact Nat.mul_le_mul_left _ h₁)
  rw [←Nat.mul_pow,←Nat.mul_pow,Nat.mul_assoc k,←hh] at h₃
  have h₄ : k*(v*(a₀*a₁))≤v*(a₂*a₃) :=
    Nat.le_of_not_lt fun hl=>Nat.not_le_of_lt (Nat.pow_lt_pow_left hl (by decide : 6≠0)) h₃
  rw [Nat.mul_left_comm] at h₄
  apply Nat.le_of_mul_le_mul_right _ hx
  have h₅ := Nat.le_of_mul_le_mul_left h₄ hv
  rw [Nat.mul_assoc,Nat.mul_assoc y,Nat.mul_left_comm y]
  exact Nat.le_trans h₅ (Nat.mul_le_mul_left _ ha)

theorem Prior.interp_extra_gain (h : Prior (2*q*(r*(s*x)))) (hx : 1<x)
    (hr : 100≤r) (hs : r<s) (hq : ¬2∣q)
    (hb : (k*InterpBill q r s x)^6 ≤ (InterpGain q r s x)^6*Q 2 x) :
    k*a (r*(s*x)) ≤ Q 2 (q*(r*(s*x)))*a (r*(s*x)-1) := by
  have hq' : 0<q := by omega
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) (by omega : 0<x))
  have hv := Nat.mul_pos hq' hz
  have ha := interp_extra_balance_both (by omega : 1<r) (by omega : 1<s) hx hq'
  have hc := h.interp_extra_relative hx hr hs hq
  apply interp_extra_pay ha hc hb _ _ (positive hv)
  · rw [quot,←Nat.mul_assoc 2 q]
    exact term_mono (Nat.sub_le ..)
  have hh := Nat.le_mul_of_pos_left x hq'
  exact Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega)))
    (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.interp_extra_balance
#print axioms A211384Rounding.interp_extra_balance_both
#print axioms A211384Rounding.interp_extra_pay
#print axioms A211384Rounding.Prior.interp_extra_gain
