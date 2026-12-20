import A211384Track22FiniteSpanNearLoose

/-!
# Settling three doubling quotients with the largest base at least twice the smallest
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_near_wide (h : Prior n) {j : Nat}
    (hk : 10≤k) (hj : 0<j) (hm : 10≤m) (hj' : j≤m)
    (hi : 2*j≤k) (hd : 10*m≤28*x) (hn : 210*x≤n) (he : 6*k≤28*x) :
    Q 2 k*Q 2 m*Q 2 j≤a (28*x) := by
  have ha : a (2*k)*a (2*m)*a (2*j)≤a (28*x)*a k*a m := by
    by_cases hl : 2*m≤k
    · have h₁ := h.product (by decide : 0<3) (by decide : 0<2)
        (by omega : 1<m) (.inl (by decide)) (by omega)
      have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*j≤3*m)) (Nat.le_refl _)) h₁
      have h₃ := h.product (by decide : 0<3) (by decide : 0<2)
        (by omega : 1<k) (.inl (by decide)) (by omega)
      have h₄ := Nat.le_trans (Nat.mul_le_mul_right (a (2*k))
        (term_mono (by omega : 3*(2*m)≤3*k))) (Nat.le_trans h₃
          (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(2*k)≤28*x))))
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_right (a (2*k)) h₂)
        (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (a m) h₄)))
    have h₁ := h.product (by decide : 0<5) (by decide : 0<2)
      (by omega : 1<m) (.inl (by decide)) (by omega)
    have h₂ := Nat.le_trans (Nat.mul_le_mul_right (a (2*m))
      (term_mono (by omega : 2*k≤5*m))) (Nat.le_trans h₁
        (Nat.mul_le_mul_right _ (term_mono (by omega : 5*(2*m)≤28*x))))
    rw [Nat.mul_right_comm (a (28*x))]
    exact Nat.mul_le_mul h₂ (term_mono hi)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<k))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<m))
  apply Nat.le_of_mul_le_mul_right _ (positive hj)
  rw [←quot 2 k,←quot 2 m,←quot 2 j] at ha
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha
    (Nat.le_mul_of_pos_right _ (positive hj)))

theorem Prior.span_near_low {b : Nat} (h : Prior n) (hc : SpanHalf x v)
    (hb : SpanSmallFee x b) (hn : 210*x≤n) (hd : 22*k<105*x) (hk : 15≤k) :
    48*b*Q 2 k≤a (140*v) := by
  by_cases hh : 38*k<105*x
  · exact h.span_near_lower hc hb hn hh hk
  have h₀ : 11*v≤x ∧ x≤13*v := by clear hb;unfold SpanHalf at hc;omega
  have hh' : 48*b≤a k := by
    rcases hb with rfl|⟨w,hw,hw',rfl⟩
    · exact Nat.le_trans (by decide : 48*1≤a 15) (term_mono hk)
    have hi : 48≤a (140*w) := by have := above (by omega : 1<140*w);omega
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hi) (by rw [quot];exact term_mono (by omega))
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh') (by rw [quot];exact term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_near_wide
#print axioms A211384Rounding.Prior.span_near_low
