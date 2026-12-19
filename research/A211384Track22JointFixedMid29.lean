import A211384Track22JointFixedStep

/-!
# An intermediate estimate at twenty-nine
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_product_29 (h : Prior n)
    (hy : 10000≤y) (hu : 2*z≤29*y) (hn : 58*y<n)
    (hc : Q 2 y≤b) (hf : Q 2 z≤b) (hg : Q 2 (29*y)≤b) :
    a (if z≤10*y then 10*y else 6*y)*a z≤b^3*a (29*y)*a y := by
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a z) hf
  have hh := Nat.mul_le_mul_right (a (29*y)) hg
  have hp := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<y)) hc
  rw [quot] at ha hb hh
  by_cases he : z≤10*y
  · rw [if_pos he]
    have h₁ := h.product (by decide : 0<5) (by decide : 0<5)
      (by omega : 1<2*y) (.inr (by decide)) (by omega)
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 10*y≤5*(2*y)))
      (term_mono (by omega : z≤5*(2*y))))
    apply Nat.le_trans h₁
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) hh) ha)
    rw [Nat.mul_mul_mul_comm,←Nat.pow_two,Nat.mul_assoc (b^3)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))
  rw [if_neg he]
  have h₁ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<2*y) (.inr (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<6*y) (.inl (by decide)) (by omega)
  have h₃ : a (6*y)*a (6*y)≤b*a z*(b*a y) := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 6*y≤3*(2*y)))
      (term_mono (by omega : 6*y≤3*(2*y))))
    exact Nat.le_trans h₁ (Nat.mul_le_mul
      (Nat.le_trans (term_mono (by omega : 3*(3*(2*y))≤2*z)) hb) ha)
  have h₄ : a z*a z≤b*a (29*y)*a (6*y) := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : z≤3*(6*y)))
      (term_mono (by omega : z≤3*(6*y))))
    exact Nat.le_trans h₂ (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega)) hh))
  have h₅ := Nat.mul_le_mul_right (a (6*y)) h₄
  rw [Nat.mul_assoc _ (a (6*y))] at h₅
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₃)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.pow_succ b 2,Nat.pow_two]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl : a (6*y)*a z*a z=a z*a z*a (6*y)))
  exact Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_product_29
