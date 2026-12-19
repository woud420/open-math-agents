import A211384Track22InterpExtraShift

/-!
# Constant multipliers fitting at any sufficiently large pair
-/
namespace A211384Rounding

variable {r s d k b m : Nat}

theorem interp_extra_fit (hr : 0<r) (hs : 0<s) (hd : 0<d) (hb : 0<b)
    (hk : 0<k) (hl : k*((r+(d-1))*(s+(2*d-1))+2*b*d)≤m*d) :
    InterpShiftPlan r s d b k m := by
  obtain ⟨u,hu,h₁,h₂⟩ := ceil_mul hd hr
  obtain ⟨v,hv,ho,h₃,h₄⟩ := interp_odd_near hd hs
  obtain ⟨i,hi,hi',h₅,h₆⟩ := interp_odd_near hb (Nat.mul_pos hu (Nat.mul_pos hv hd))
  refine ⟨u,v,i,hu,hv,hi,.inr ho,.inr hi',h₁,h₃,h₅,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=d)
  have h₇ := Nat.mul_lt_mul_of_pos_right h₆ hd
  rw [Nat.add_mul,Nat.mul_right_comm u] at h₇
  have h₈ := Nat.mul_le_mul (show u*d≤r+(d-1) by omega)
    (show v*d≤s+(2*d-1) by omega)
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) hk) hl

theorem interp_extra_size (hr : 100≤r) (hs : r<s) :
    5*((r+5)*(s+11)+12)≤r*s*6 := by
  have hh := Nat.mul_le_mul (show 45≤r-55 by omega) (show 75≤s-25 by omega)
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_comm r 25] at hh
  have hu := Nat.mul_le_mul_left r (show 25≤s by omega)
  rw [Nat.mul_comm r 25] at hu
  rw [Nat.add_mul r,Nat.mul_add r,Nat.mul_comm r 11]
  omega

set_option maxHeartbeats 800000 in
theorem interp_extra_lower (hr : 100≤r) (hs : r<s) :
    InterpShiftPlan r s 6 1 5 (r*s) ∧ InterpShiftPlan r s 5 1 4 (r*s) ∧
    InterpShiftPlan r s 4 2 3 (r*s) := by
  have hh := interp_extra_size hr hs
  have ha := Nat.mul_le_mul (show r+4≤r+5 by omega) (show s+9≤s+11 by omega)
  have hb := Nat.mul_le_mul (show r+3≤r+4 by omega) (show s+7≤s+9 by omega)
  have hc := Nat.mul_le_mul hr (show 100≤s by omega)
  constructor
  · exact interp_extra_fit (by omega) (by omega) (by decide) (by decide) (by decide) hh
  constructor
  · have ht : 4*((r+4)*(s+9)+10)≤r*s*5 := by omega
    exact interp_extra_fit (by omega) (by omega) (by decide) (by decide) (by decide) ht
  have ht : 3*((r+3)*(s+7)+16)≤r*s*4 := by omega
  exact interp_extra_fit (by omega) (by omega) (by decide) (by decide) (by decide) ht

theorem interp_extra_upper (hr : 100≤r) (hs : r<s) :
    InterpShiftPlan r s 3 1 4 (2*(r*s)) ∧ InterpShiftPlan r s 4 1 6 (2*(r*s)) := by
  have hh := interp_extra_size hr hs
  have ha := Nat.mul_le_mul (show r+3≤r+5 by omega) (show s+7≤s+11 by omega)
  have hb := Nat.mul_le_mul (show r+2≤r+3 by omega) (show s+5≤s+7 by omega)
  exact ⟨interp_extra_fit (by omega) (by omega) (by decide) (by decide) (by decide) (by simp only [Nat.reduceMul,Nat.reduceSub];omega),
    interp_extra_fit (by omega) (by omega) (by decide) (by decide) (by decide) (by simp only [Nat.reduceMul,Nat.reduceSub];omega)⟩

end A211384Rounding
#print axioms A211384Rounding.interp_extra_fit
#print axioms A211384Rounding.interp_extra_size
#print axioms A211384Rounding.interp_extra_lower
#print axioms A211384Rounding.interp_extra_upper
