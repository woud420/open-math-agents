import A211384Track22FiniteTernaryFour

/-!
# Eliminating the odd support three, seven, eleven, thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ternary_weight (hx : 0<x) (hc : SpanSupport 3 r s t x)
    (hr : 1<r) (hs : 1<s) (ht : 1<t) :
    modulus (3*(r*(s*(t*x))))*(a (r*(t*x))*a (s*(t*x))*a (r*(s*x))) ≤
      a (r*(s*(t*x)))*a (3*(r*(t*x)))*a (3*(s*(t*x)))*a (3*(r*(s*x))) := by
  have hh := Nat.mul_le_mul_right (a (r*(s*x))) (span_four threePrime hr hs ht hx hc)
  rw [Nat.mul_assoc _ (Q ..),quot, Nat.mul_assoc (modulus ..),Nat.mul_assoc (modulus ..)] at hh
  exact hh

theorem Prior.ternary_seven (h : Prior n) (hx : 0<x) (hc : SpanSupport 3 7 11 13 x)
    (hd : 3003*x≤2*u) (he : 5*(3003*x)≤6*v) (hn : v<n) :
    modulus (3003*x)*a (77*x)≤a u*a v := by
  have h₁ := h.product (by decide : 0<3) (by decide : 0<5) (by omega : 1<91*x)
    (.inl (by decide)) (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul
      (term_mono (by omega : 3*(7*(13*x))≤3*(91*x)))
      (term_mono (by omega : 3*(11*(13*x))≤5*(91*x))))
    (Nat.le_trans h₁ (Nat.mul_le_mul (term_mono (by omega : 3*(5*(91*x))≤u))
      (term_mono (by omega : 91*x≤7*(13*x)))))
  have h₂ := h.product (by decide : 0<2) (by decide : 0<9) (by omega : 1<116*x)
    (.inr (by decide)) (by omega)
  have hb := Nat.le_trans (Nat.mul_le_mul
      (term_mono (by omega : 3*(7*(11*x))≤2*(116*x)))
      (term_mono (by omega : 7*(11*(13*x))≤9*(116*x))))
    (Nat.le_trans h₂ (Nat.mul_le_mul (term_mono (by omega : 2*(9*(116*x))≤v))
      (term_mono (by omega : 116*x≤11*(13*x)))))
  have hh := ternary_weight hx hc (by decide) (by decide) (by decide)
  rw [show 3*(7*(11*(13*x)))=3003*x by omega] at hh
  rw [show 7*(11*x)=77*x by omega] at hh hb
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (positive (by omega : 0<7*(13*x))) (positive (by omega : 0<11*(13*x))))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh (Nat.le_trans
    (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq (by ac_rfl)))))

end A211384Rounding
#print axioms A211384Rounding.ternary_weight
#print axioms A211384Rounding.Prior.ternary_seven
