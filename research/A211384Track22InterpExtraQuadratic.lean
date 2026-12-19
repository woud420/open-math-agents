import A211384Track22InterpExtraBinary

/-!
# Quadratic control of quotient loss without an index-size condition
-/
namespace A211384Rounding

variable {z j m q x y u r : Nat}

theorem interp_extra_slot_square {v : Nat} (hj : 0<j) (hv : 2≤v)
    (h : j*(j+1)<v*((j+1)+2*(j+1))) : (j+1)^2≤2*j*(2*v) := by
  rw [show j+1+2*(j+1)=3*(j+1) by omega,←Nat.mul_assoc v] at h
  have hl := Nat.lt_of_mul_lt_mul_right h
  rw [Nat.pow_two]
  by_cases ht : j≤2
  · exact Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul (by omega : 3*(j+1)≤2*j*2) (by omega : j+1≤v*3))
    (Nat.le_of_eq (by ac_rfl))

theorem interp_extra_quadratic_aux (hm : 0<m) (hj : m≤j)
    (hr : 0<r) (h₁ : 2*a (z-1)<a z)
    (h₂ : m*u≤(j+1)*r)
    (h₃ : ExtraAvailable z j m (j+1)) :
    m*u^2*a (z-1)<2*r^2*a z := by
  have hl : (j+1)^2*a (z-1)<2*m*a z := by
    rcases h₃ with ⟨he,hf⟩|⟨v,hv,h₄,h₅⟩
    · rw [he,hf]
      simp only [Nat.reduceAdd,Nat.reducePow,Nat.mul_one]
      omega
    have hy := interp_extra_slot_square (by omega) hv h₄
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul hy (by omega : a (z-1)≤a (z-1)+2))
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₅ (by decide : 0<2))
        (Nat.le_of_eq (by ac_rfl)))
  have ht := Nat.pow_le_pow_left h₂ 2
  rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two m] at ht
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (a (z-1)) ht) (by
    rw [Nat.mul_right_comm ((j+1)^2)]
    exact Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos hr))
  apply Nat.lt_of_mul_lt_mul_left (a:=m)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le hh (Nat.le_of_eq (by ac_rfl)))

theorem Peak.interp_extra_quadratic (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hc : 2*G 2 q z≤a (z-1)) :
    multiplier (2*q*z)*Q 2 z^2*a (z-1)<2*Q 2 (q*z)^2*a z := by
  have hq := h.pair.right.large
  have hh := h.crossing (by omega)
  have hj : slots 2 q z≤G 2 q z-1 := Nat.div_le_self ..
  have hg := hh.gpos
  exact interp_extra_quadratic_aux (mul_pos_of_step (Nat.mul_pos (by omega) (by omega))) hh.slots_ge
    (q_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
    (h.step_strict (by omega) (by omega) hs hf) hh.loss_slots
    (h.interp_extra_binary hz hs hf (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.interp_extra_slot_square
#print axioms A211384Rounding.interp_extra_quadratic_aux
#print axioms A211384Rounding.Peak.interp_extra_quadratic
