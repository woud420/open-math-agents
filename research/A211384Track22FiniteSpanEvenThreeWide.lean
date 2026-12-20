import A211384Track22FiniteSpanEvenThreeOne

/-!
# A strict product inequality for the corner
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_three_price {b : Nat} (hx : 0<x) (hv : 0<v) (hb : 0<b)
    (j : Nat) (hc : a (420*x)*a j∣a (105*x)*spanThreeCover x v b) :
    a (420*x)*(a j*a (28*x)*a (20*x)*a (140*v)) ≤
    a (105*x)*(a (140*x)*a (84*x)*a (60*x)*a (420*v))*b := by
  have hh := Nat.le_of_dvd (by
    unfold spanThreeCover
    repeat' first | apply Nat.mul_pos | apply q_pos | apply positive | omega) hc
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (a (28*x)*a (20*x)*a (140*v)) hh) ?_)
  rw [show 84*x=3*(28*x) by omega,show 60*x=3*(20*x) by omega,show 420*v=3*(140*v) by omega,
    ←quot 3 (28*x),←quot 3 (20*x),←quot 3 (140*v)]
  unfold spanThreeCover
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.span_three_pair (h : Prior n) (hx : 11*v≤x) (hv : 0<v)
    (hn : 210*x≤n) :
    a (84*x)*a (420*v)≤a (210*x-1)*a (20*x) := by
  have hh := h.product (by decide : 0<5) (by decide : 0<2)
    (by omega : 1<20*x) (.inl (by decide)) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
    (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono (by omega))))

theorem Prior.span_three_last (h : Prior n) (hx : 11*v≤x) (hv : 0<v)
    (hn : 210*x≤n) :
    a (105*x-3)*a (60*x)≤a (210*x-1)*a (35*x) := by
  have hh := h.product (by decide : 0<3) (by decide : 0<2)
    (by omega : 1<35*x-1) (.inl (by decide)) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
    (Nat.le_trans hh (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))))

theorem Prior.span_three_strict {b : Nat} (h : Prior n) (hx : 11*v≤x) (hv : 0<v)
    (hb : 0<b) (hn : 210*x≤n) (hc : SpanThreeRest x v b)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hh : a (210*x-1)^3<8*a (420*x)) :
    a (105*x-3)*a (28*x)*a (140*v)<8*a (105*x)*b := by
  have h₁ := span_three_price (by omega) hv hb _ (hc.second he hf)
  have h₂ := Nat.mul_le_mul (term_mono (by omega : 140*x≤210*x-1))
    (Nat.mul_le_mul (h.span_three_pair hx hv hn) (h.span_three_last hx hv hn))
  rw [Nat.pow_succ,Nat.pow_two] at hh
  have h₃ := Nat.mul_lt_mul_of_pos_right hh (Nat.mul_pos (positive (by omega : 0<35*x))
    (positive (by omega : 0<20*x)))
  apply Nat.lt_of_mul_lt_mul_left (a:=a (420*x)*(a (35*x)*a (20*x)))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left (a (105*x-3)) h₁) (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (a (105*x)*b) h₂)
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
          (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₃
            (Nat.mul_pos (positive (by omega : 0<105*x)) hb)) (Nat.le_of_eq (by ac_rfl)))))))

end A211384Rounding
#print axioms A211384Rounding.span_three_price
#print axioms A211384Rounding.Prior.span_three_pair
#print axioms A211384Rounding.Prior.span_three_last
#print axioms A211384Rounding.Prior.span_three_strict
