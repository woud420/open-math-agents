import A211384Track22FiniteSpanEvenThreeReset

/-!
# The half index has an exceptional immediate predecessor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanNear (x v b d : Nat) := (d=105*x-1 ∨ d=105*x-2) ∧
  a (105*x-3)*a (28*x)*a (140*v)<48*modulus d*b

theorem Prior.span_three_near {b : Nat} (h : Prior n) (hx : 11*v≤x) (hv : 0<v)
    (hb : 0<b) (h₀ : 8*b≤a (140*v)) (hn : 210*x≤n) (hc : SpanThreeRest x v b)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hh : a (210*x-1)^3<8*a (420*x)) : ∃ d, SpanNear x v b d := by
  have h₁ := h.span_three_strict hx hv hb hn hc he hf hh
  have h₂ := h.span_three_nonreset hx hv hb h₀ hn hc he hf hh
  have h₃ := step_le (by omega : 3≤105*x-1)
  have h₄ := step_le (by omega : 3≤105*x-2)
  have h₅ : a (105*x)≤2*a (105*x-1) :=
    Nat.le_of_not_lt fun he' => h₂ (reset_large (by omega) he')
  have h₇ : 6*a (105*x-3)≤a (105*x) := by
    have hg := above (by omega : 1<28*x)
    have hi := Nat.mul_le_mul (by omega : 6≤a (28*x)) h₀
    rw [Nat.mul_assoc] at h₁
    have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (a (105*x-3)) hi) h₁
    rw [show a (105*x-3)*(6*(8*b))=8*(6*a (105*x-3))*b by ac_rfl] at ht
    exact (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right ht)).le
  rw [show 105*x-1-1=105*x-2 by omega] at h₃
  rw [show 105*x-2-1=105*x-3 by omega] at h₄
  rcases (by omega : a (105*x)≤6*modulus (105*x-1) ∨ a (105*x)≤6*modulus (105*x-2))
    with ha|ha
  · exact ⟨105*x-1,.inl rfl,Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_right _ (by omega))⟩
  exact ⟨105*x-2,.inr rfl,Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_right _ (by omega))⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_three_near
