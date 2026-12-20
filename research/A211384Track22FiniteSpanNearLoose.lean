import A211384Track22FiniteSpanNearPack

/-!
# Three doubling quotients with widely spaced primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_near_loose (h : Prior n) {j : Nat}
    (hk : 10≤k) (hj : 0<j) (hm : 10≤m) (hm' : m≤k) (hj' : j≤m)
    (hi : 3*m≤2*k) (hd : 10*k≤28*x) (hn : 210*x≤n) :
    Q 2 k*Q 2 m*Q 2 j≤a (28*x) := by
  have h₁ := h.product (by decide : 0<3) (by decide : 0<2)
    (by omega : 1<m) (.inl (by decide)) (by omega)
  have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*j≤3*m)) (Nat.le_refl _)) h₁
  have h₃ := h.product (by decide : 0<5) (by decide : 0<2)
    (by omega : 1<k) (.inl (by decide)) (by omega)
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*k))
    (term_mono (by omega : 3*(2*m)≤5*k))) (Nat.le_trans h₃
      (Nat.mul_le_mul_right _ (term_mono (by omega : 5*(2*k)≤28*x))))
  have h₅ := Nat.le_trans (Nat.mul_le_mul_right (a (2*k)) h₂)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a m) h₄))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<k))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  apply Nat.le_of_mul_le_mul_right _ (positive hj)
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at h₅
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅
    (Nat.le_mul_of_pos_right _ (positive hj)))

theorem Prior.span_near_middle (h : Prior n) {j : Nat}
    (hk : 10≤k) (hj : 0<j) (hm : 10≤m) (hm' : m≤k) (hj' : j≤m)
    (hi : 3*m≤2*k) (hd : 14*m≤28*x) (hn : 210*x≤n) (he : 4*k+6≤7*m) :
    Q 2 k*Q 2 m*Q 2 j≤a (28*x) := by
  have h₁ := h.span_cover (by decide : 0<3) (by decide : 0<2)
    (by decide) (by omega : 3<2*k) (by omega : 0<2*j) (by omega : 2*k≤3*k) (by omega)
    (by omega : 2*(2*k)+3*2≤7*m+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h₁
  have h₂ := h.product (by decide : 0<7) (by decide : 0<2)
    (by omega : 1<m) (.inl (by decide)) (by omega)
  have h₃ := Nat.le_trans h₂ (Nat.mul_le_mul_right _
    (term_mono (by omega : 7*(2*m)≤28*x)))
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m)) h₁)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a k) h₃))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<k))
  apply Nat.le_of_mul_le_mul_right _ (positive hj)
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at h₄
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₄
    (Nat.le_mul_of_pos_right _ (positive hj)))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_near_loose
#print axioms A211384Rounding.Prior.span_near_middle
