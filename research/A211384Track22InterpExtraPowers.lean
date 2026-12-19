import A211384Track22InterpExtraFit

/-!
# Two powers at the doubling endpoint and three at the earlier jump
-/
namespace A211384Rounding

variable {r s x n b c d u v w : Nat}

theorem interp_extra_product (hr : 0<u)
    (h₁ : b*d≤c*u) (h₂ : b*u≤c*w) :
    b^2*d≤c^2*w := by
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul h₁ h₂)
    (Nat.le_of_eq (by ac_rfl)))

theorem interp_extra_product_three (hr : 0<u) (hs : 0<v)
    (h₁ : b*d≤c*u) (h₂ : b*u≤c*v) (h₃ : b*v≤c*w) :
    b^3*d≤c^3*w := by
  have hh := interp_extra_product hr h₁ h₂
  apply Nat.le_of_mul_le_mul_right _ hs
  rw [Nat.pow_succ,Nat.pow_succ c]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul hh h₃)
    (Nat.le_of_eq (by ac_rfl)))

theorem Prior.interp_extra_cube (h : Prior n) (hx : 1<x)
    (hr : 100≤r) (hs : r<s) (hn : r*(s*x)≤n) :
    (Q r x*a (s*x))^3 ≤ a (r*(s*x)-1)^3*Q 2 x := by
  obtain ⟨h₁,h₂,h₃⟩ := interp_extra_lower hr hs
  rw [←Nat.mul_assoc] at hn ⊢
  have ha := h₁.bound h hx (by decide) (by decide) (by decide) hn
  have hb := h₂.bound h hx (by decide) (by decide) (by decide) hn
  have hc := h₃.bound h hx (by decide) (by decide) (by decide) hn
  rw [Nat.one_mul] at ha hb
  have hd := interp_extra_product_three (q_pos (by decide) (by omega))
    (q_pos (by decide) (by omega)) hc hb ha
  have he := q_mul (u:=3) (by decide : 0<2) (by omega : 0<x)
  rw [show 3*2=6 by decide] at he
  rw [he,Nat.mul_comm (Q 3 (2*x)),←Nat.mul_assoc] at hd
  exact Nat.le_of_mul_le_mul_right hd (q_pos (by decide) (by omega))

theorem Prior.interp_extra_square (h : Prior n) (hx : 1<x)
    (hr : 100≤r) (hs : r<s) (hn : 2*(r*(s*x))≤n) :
    (Q r x*a (s*x))^2*Q 2 (3*x) ≤ a (2*(r*(s*x))-1)^2 := by
  obtain ⟨h₁,h₂⟩ := interp_extra_upper hr hs
  rw [←Nat.mul_assoc r s,←Nat.mul_assoc 2] at hn ⊢
  have ha := h₁.bound h hx (by decide) (by decide) (by decide) hn
  have hb := h₂.bound h hx (by decide) (by decide) (by decide) hn
  rw [Nat.one_mul] at ha hb
  have hc := interp_extra_product (q_pos (by decide) (by omega)) hb ha
  have he := q_mul (u:=2) (by decide : 0<3) (by omega : 0<x)
  rw [show 2*3=6 by decide] at he
  rw [he,←Nat.mul_assoc] at hc
  exact Nat.le_of_mul_le_mul_right hc (q_pos (by decide) (by omega))

end A211384Rounding
#print axioms A211384Rounding.interp_extra_product
#print axioms A211384Rounding.interp_extra_product_three
#print axioms A211384Rounding.Prior.interp_extra_cube
#print axioms A211384Rounding.Prior.interp_extra_square
