import A211384Track22InterpFarSmall

/-!
# Two explicit products at the smallest exceptional pair
-/
namespace A211384Rounding

variable {x q : Nat}

theorem Prior.interp_last_three (h : Prior (2*(3*(7*(3*x))))) (hx : 1<x)
    (ha : Q 3 (7*x)=Q 3 x) (hb : Q 3 (7*(3*x))=Q 3 (3*x)) :
    a (3*(7*x)) ≤ Q 2 (3*(7*(3*x)))*a (3*(7*x)-1) := by
  have h₁ := h.product (by decide : 0<4) (by decide : 0<5) hx (.inr (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<4*x)
    (.inr (by decide)) (by omega)
  have h₃ := h.product (by decide : 0<5) (by decide : 0<5) (by omega : 1<5*x)
    (.inl (by decide)) (by omega)
  have h₄ := Nat.le_trans (Nat.mul_le_mul
    (term_mono (by omega : 7*x≤2*(4*x))) (term_mono (by omega : 3*(3*x)≤3*(4*x)))) h₂
  have h₅ := Nat.le_trans (Nat.mul_le_mul
    (term_mono (by omega : 2*(3*(4*x))≤5*(5*x))) (term_mono (by omega : 7*(3*x)≤5*(5*x)))) h₃
  have h₆ := Nat.le_trans h₁ (Nat.mul_le_mul_right _ (term_mono (by omega : 4*(5*x)≤3*(7*x)-1)))
  have h₇ := Nat.le_trans h₅ (Nat.mul_le_mul_right _ (term_mono (by omega :
    5*(5*(5*x))≤2*(3*(7*(3*x))))))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<3*(7*(3*x))))
  rw [Nat.mul_right_comm,quot]
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [Nat.mul_right_comm _ (a (3*(7*(3*x)))),face_product ha,←quot 3 (7*(3*x)),hb,
    Nat.mul_mul_mul_comm,Nat.mul_comm (a (3*x)),quot]
  have h₈ := Nat.mul_le_mul h₄ h₇
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<2*(3*(4*x))))
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₈ ?_)
  have h₉ := Nat.mul_le_mul_left (a (2*(3*(4*x)))*a (2*(3*(7*(3*x))))) h₆
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₉ (Nat.le_of_eq (by ac_rfl)))

theorem Prior.interp_last_five (h : Prior (2*(3*(7*(5*x))))) (hx : 1<x)
    (ha : Q 3 (7*x)=Q 3 x) (hb : Q 3 (7*(5*x))=Q 3 (5*x)) :
    a (3*(7*x)) ≤ Q 2 (3*(7*(5*x)))*a (3*(7*x)-1) := by
  have h₁ := h.product (by decide : 0<3) (by decide : 0<30) hx (.inl (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<5*x)
    (.inr (by decide)) (by omega)
  have h₃ := h.product (by decide : 0<2) (by decide : 0<5) (by omega : 1<20*x)
    (.inr (by decide)) (by omega)
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right _ (term_mono (by omega : 7*x≤2*(5*x))))
    (Nat.le_trans h₂ (Nat.mul_le_mul_right _ (term_mono (by omega : 2*(3*(5*x))≤30*x))))
  have h₅ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 7*(5*x)≤2*(20*x)))
    (term_mono (by omega : 3*(30*x)≤5*(20*x)))) (Nat.le_trans h₃ (Nat.mul_le_mul
      (term_mono (by omega : 2*(5*(20*x))≤2*(3*(7*(5*x)))))
      (term_mono (by omega : 20*x≤3*(7*x)-1))))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<3*(7*(5*x))))
  rw [Nat.mul_right_comm,quot]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<x))
    (positive (by omega : 0<5*x)))
  rw [Nat.mul_mul_mul_comm,face_product ha,face_product hb]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<30*x))
    (positive (by omega : 0<3*(30*x))))
  have h₆ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₄) h₅
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_last_three
#print axioms A211384Rounding.Prior.interp_last_five
