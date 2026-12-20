import A211384Track22FiniteSpanEvenThreeWide

/-!
# Eliminating every fourth odd prime beyond thirteen
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_three_reduce {b : Nat} (h : Prior n) (hx : 15*v≤x) (hv : 0<v)
    (hb : 0<b) (h₀ : b≤a (20*x)) (hn : 210*x≤n) (hc : SpanThreeRest x v b)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x)) :
    8*a (420*x)≤a (210*x-1)^3 := by
  have h₁ := span_three_price (by omega) hv hb _ (hc.second he hf)
  have hh := h.product (by decide : 0<3) (by decide : 0<2)
    (by omega : 1<30*x) (.inl (by decide)) (by omega)
  have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 84*x≤3*(30*x)))
    (term_mono (by omega : 60*x≤2*(30*x)))) (Nat.le_trans hh
      (Nat.mul_le_mul (term_mono (by omega : 3*(2*(30*x))≤210*x-1)) (term_mono (by omega : 30*x≤35*x))))
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul (term_mono (by omega : 105*x≤210*x-1))
    (term_mono (by omega : 140*x≤210*x-1))) (Nat.mul_le_mul h₂
      (Nat.mul_le_mul (term_mono (by omega : 420*v≤28*x)) h₀))
  have h₄ : 8≤a (140*v) := by have := above (by omega : 1<140*v);omega
  rw [Nat.pow_succ,Nat.pow_two]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos
    (positive (by omega : 0<35*x)) (positive (by omega : 0<28*x))) (positive (by omega : 0<20*x)))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₄))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₁
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₃ (Nat.le_of_eq (by ac_rfl))))))

theorem SpanThreeRest.five_cost (hx : 21*w≤x) (hw : 0<w) :
    Q 3 (140*w)≤a (20*x) := by
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<140*w)))
    (by rw [quot];exact term_mono (by omega))

theorem SpanThreeRest.five_large (hx : 3*w≤v) (hw : 0<w) :
    8*Q 3 (140*w)≤a (140*v) := by
  have ht : 8≤a (140*w) := by have := above (by omega : 1<140*w);omega
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ht) (by rw [quot];exact term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_three_reduce
#print axioms A211384Rounding.SpanThreeRest.five_cost
#print axioms A211384Rounding.SpanThreeRest.five_large
