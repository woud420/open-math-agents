import A211384Track22InterpExtraGeneralBound
import A211384Track22TriShift

/-!
# Spending a single doubling on three copies of the deletion product
-/
namespace A211384Rounding

variable {s x n i d v u r A B C D E F : Nat}

theorem interp_extra_three_aux (hc : 0<C)
    (h₁ : A^3*C≤D) (h₂ : B*E≤D*C) (h₃ : B^2≤F*E) :
    (A*B)^3≤D^2*F := by
  rw [Nat.mul_pow,Nat.pow_succ B 2,Nat.pow_two D]
  apply Nat.le_of_mul_le_mul_right _ hc
  have hv := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.le_refl F)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ h₃))) ?_
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hv (Nat.le_of_eq (by ac_rfl)))

theorem Prior.interp_extra_upper (h : Prior n) (hx : 1<x) (hd : 0<d)
    (hl : s≤5*d) (hu : 25*d≤6*s) (hn : 2*(3*(s*x))<n) :
    a (s*x)^2≤a (2*(3*(s*x)))*a (d*x) := by
  have h₁ := Nat.mul_le_mul_right x hl
  have h₂ := Nat.mul_le_mul_right x hu
  have h₃ := Nat.le_mul_of_pos_left x hd
  rw [Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₂
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul (term_mono h₁) (term_mono h₁))
    (Nat.le_trans (h.product (by decide) (by decide) (by omega) (.inl (by decide))
      (by omega)) (Nat.mul_le_mul_right _ (term_mono (by omega))))

theorem Prior.interp_extra_third (h : Prior n) (hx : 1<x) (hi : 0<i)
    (hl : s≤10*i) (hu : 9*i<s) (hn : 2*(3*(s*x))<n) :
    (Q 3 x*a (s*x))^3≤a (3*(s*x)-1)^2*a (2*(3*(s*x))) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hu (by omega : 0<x)
  rw [Nat.mul_assoc] at h₁
  have h₂ := h.tri_repeat (m:=3) (by decide : 0<3) (by decide) hx hi (by
    rw [show 3^3=27 by decide];omega)
  apply interp_extra_three_aux (positive (Nat.mul_pos hi (by omega : 0<x))) (Nat.le_trans h₂
    (term_mono (by rw [show 3^3=27 by decide];omega))) _ (h.interp_extra_upper hx
    (d:=2*i) (by omega) (by omega) (by omega) hn)
  rw [←Nat.mul_assoc 3]
  exact h.interp_extra_fold (i:=i) hx (by decide : 0<11) (by decide : 0<2) hi
    (.inl (by decide)) (by omega) (by omega) (by omega) (by rw [Nat.mul_assoc];omega)

end A211384Rounding
#print axioms A211384Rounding.interp_extra_three_aux
#print axioms A211384Rounding.Prior.interp_extra_upper
#print axioms A211384Rounding.Prior.interp_extra_third
