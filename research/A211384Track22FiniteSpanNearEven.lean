import A211384Track22FiniteSpanNearOdd

/-!
# A pair of earlier doubling quotients below four fifteenths
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanSmallFee (x b : Nat) := b=1 ∨ ∃ w, 0<w ∧ 300*w≤x ∧ b=Q 3 (140*w)

theorem SpanSmallFee.small {b : Nat} (h : SpanSmallFee x b) : SpanSmall x b := by
  rcases h with rfl|⟨w,hw,hh,rfl⟩
  · exact .inl rfl
  exact .inr ⟨w,hw,by omega,rfl⟩

theorem Prior.span_near_even {b : Nat} (h : Prior n) (hc' : SpanHalf x v)
    (hb : SpanSmallFee x b) (hx : 11≤x) (hn : 210*x≤n)
    (hd : 2*(r*(s*(t*y)))<105*x)
    (hi : 11≤r) (hj : r<s) (hl : 17≤s) (ht : 19≤t)
    (hy : 0<y) (hc : SpanSupport 2 r s t y) :
    48*modulus (2*(r*(s*(t*y))))*b≤a (105*x-3)*a (28*x)*a (140*v) := by
  have h₀ := term_mono (by omega : r*(s*(t*y))≤105*x-3)
  have h₁ := Nat.mul_le_mul_right (s*(t*y)) hi
  have h₂ := Nat.mul_le_mul_right (r*(t*y)) hl
  have h₃ := Nat.mul_le_mul_right (r*(s*y)) ht
  rw [Nat.mul_left_comm s r] at h₂
  rw [Nat.mul_left_comm t r,Nat.mul_left_comm t s] at h₃
  have h₄ := Nat.mul_le_mul hi (Nat.mul_le_mul hl hy)
  have h₅ := h.span_near_lower hc' hb hn (by omega : 38*(r*(s*y))<105*x) (by omega)
  have h₆ := Nat.mul_pos (by omega : 0<t) hy
  have h₇ := h.five_pair (by omega : 1<r) hj h₆
    (by omega : 4*(s*(t*y))+6≤28*x) (by omega) (by omega)
  have h₈ := Nat.mul_pos (by omega : 0<r) h₆
  have h₉ := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive h₈)) h₇
  have ha := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) h₆)
  rw [←pitch twoPrime.large ha]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (span_delete twoPrime (by omega) (by omega) (by omega) hy hc))))
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₀ h₉) h₅))

end A211384Rounding
#print axioms A211384Rounding.SpanSmallFee.small
#print axioms A211384Rounding.Prior.span_near_even
