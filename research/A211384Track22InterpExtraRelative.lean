import A211384Track22InterpExtraPowers

/-!
# Relative interpolation with a uniform doubling gain for large pairs
-/
namespace A211384Rounding

variable {r s q x a₀ a₁ a₂ a₃ u v z : Nat}

theorem interp_extra_relative_aux (hu : 0<u) (h₁ : a₀^3≤a₁^3*u)
    (h₂ : a₂^2*u≤a₃^2) :
    (a₀*a₂)^6*u ≤ (a₁*a₃)^6 := by
  have h₃ := Nat.pow_le_pow_left h₁ 2
  have h₄ := Nat.pow_le_pow_left h₂ 3
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at h₃
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at h₄
  rw [show 3*2=6 by decide] at h₃
  rw [show 2*3=6 by decide] at h₄
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) hu)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc _ u,←Nat.pow_succ']
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul h₃ h₄)
    (Nat.le_of_eq (by ac_rfl)))

theorem Prior.interp_extra_relative (h : Prior (2*q*(r*(s*x)))) (hx : 1<x)
    (hr : 100≤r) (hs : r<s) (hq : ¬2∣q) :
    ((Q r x*a (s*x))*(Q r (q*x)*a (s*(q*x))))^6*Q 2 x ≤
      (a (r*(s*x)-1)*a (2*q*(r*(s*x))-1))^6 := by
  have hq' : 0<q := by omega
  have hi := Nat.le_mul_of_pos_left (r*(s*x)) (by omega : 0<2*q)
  have ha := h.interp_extra_cube hx hr hs hi
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q r,Nat.mul_left_comm q s] at h ⊢
  have hu := Nat.le_mul_of_pos_left x hq'
  have hb := h.interp_extra_square (by omega) hr hs (Nat.le_refl _)
  have hl := Nat.mul_le_mul_right (q*x) (show 4≤r by omega)
  have hv := Nat.le_mul_of_pos_left (q*x) (show 0<s by omega)
  have hv' := Nat.mul_le_mul_left r hv
  have hc := h.row (by decide : 0<2) (by omega : 0<3*q) hx (.inr (by omega))
    (by rw [Nat.mul_assoc 3];omega)
  rw [Nat.mul_assoc 3] at hc
  exact interp_extra_relative_aux (q_pos (by decide) (by omega)) ha
    (Nat.le_trans (Nat.mul_le_mul_left _ hc) hb)

end A211384Rounding
#print axioms A211384Rounding.interp_extra_relative_aux
#print axioms A211384Rounding.Prior.interp_extra_relative
