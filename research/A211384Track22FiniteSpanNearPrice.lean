import A211384Track22FiniteSpanNearFour

/-!
# Paying the extra quotient in an upper deletion
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_near_upper {b : Nat} (h : Prior n) (hb : SpanSmall x b)
    (hn : 210*x≤n) (hd : p*k≤8*x) (hk : 15≤k) :
    48*b*Q p k≤a (28*x) := by
  have hm : 48≤a k := Nat.le_trans (by decide : 48≤a 15) (term_mono hk)
  rw [Nat.mul_comm 48,Nat.mul_assoc b]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.mul_le_mul_right _ hm) (Nat.le_of_eq (by rw [Nat.mul_comm,quot] : a k*Q p k=a (p*k))))) ?_
  rcases hb with rfl|⟨w,hw,hw',rfl⟩
  · rw [Nat.one_mul]
    exact term_mono (by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<140*w) (by omega : 0<8*x)
  have h₃ := h.product (by decide : 0<3) hi
    (by omega : 1<140*w) (.inl (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<140*w))
  rw [Nat.mul_right_comm,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : p*k≤ i*(140*w))))
    (Nat.le_trans h₃ (Nat.mul_le_mul_right _ (term_mono (by omega))))

theorem Prior.span_near_lower {b : Nat} (h : Prior n) (hc : SpanHalf x v)
    (hb : b=1 ∨ ∃ w, 0<w ∧ 300*w≤x ∧ b=Q 3 (140*w))
    (hn : 210*x≤n) (hd : 38*k<105*x) (hk : 15≤k) :
    48*b*Q 2 k≤a (140*v) := by
  have h₀ : 11*v≤x ∧ x≤13*v := by clear hb;unfold SpanHalf at hc;omega
  by_cases hh : 3*x≤2*k
  · have hh' : 48*b≤a k := by
      rcases hb with rfl|⟨w,hw,hw',rfl⟩
      · exact Nat.le_trans (by decide : 48*1≤a 15) (term_mono hk)
      have hi : 48≤a (140*w) := by have := above (by omega : 1<140*w);omega
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hi) (by rw [quot];exact term_mono (by omega))
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh') (by rw [quot];exact term_mono (by omega))
  have hm : 48≤a k := Nat.le_trans (by decide : 48≤a 15) (term_mono hk)
  rw [Nat.mul_comm 48,Nat.mul_assoc b]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.mul_le_mul_right _ hm) (Nat.le_of_eq (by rw [Nat.mul_comm,quot] : a k*Q 2 k=a (2*k))))) ?_
  rcases hb with rfl|⟨w,hw,hw',rfl⟩
  · rw [Nat.one_mul];exact term_mono (by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<140*w) (by omega : 0<2*k)
  have h₃ := h.product (by decide : 0<3) hi
    (by omega : 1<140*w) (.inl (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<140*w))
  rw [Nat.mul_right_comm,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁))
    (Nat.le_trans h₃ (Nat.mul_le_mul_right _ (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_near_upper
#print axioms A211384Rounding.Prior.span_near_lower
