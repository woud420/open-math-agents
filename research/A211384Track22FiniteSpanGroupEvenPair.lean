import A211384Track22FiniteSpanGroupOddPrice

/-!
# Two doubled deletion intervals below an even base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_even_double (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : 3*i≤x) (hj : j< i) (hj' : 1<j) :
    Q 2 i*Q 2 j*a j≤a (2*x-1) := by
  have h₁ := h.product (by decide : 0<3) (by decide : 0<2)
    (by omega : 1< i-1) (.inl (by decide)) (by omega)
  have h₂ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*i≤3*(i-1)))
    (term_mono (by omega : 2*j≤2*(i-1)))) (Nat.le_trans h₁
      (Nat.mul_le_mul (term_mono (by omega : 3*(2*(i-1))≤2*x-1))
        (term_mono (by omega : i-1≤ i))))
  rw [←quot 2 i,←quot 2 j] at h₂
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h₂) (positive (by omega : 0< i))

theorem Prior.span_even_lanes (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : 1< i) (hj : 1<j)
    (hu : 0<u) (hv : 0<v) (hu' : ¬2∣u) (hv' : ¬2∣v)
    (h₁ : 2*k≤u*j) (h₂ : 2*(u*j)≤v*i) (h₃ : v*i<x) :
    Q 2 i*Q 2 j*Q 2 k*a k≤a (2*x-1) := by
  have ha := h.scale twoPrime hj hu (.inr hu') (by omega)
  have hb := h.scale twoPrime hi hv (.inr hv') (by omega)
  have hc := Nat.mul_le_mul ha (term_mono h₁)
  rw [quot] at hc
  have hd := Nat.mul_le_mul hb (Nat.le_trans hc (term_mono h₂))
  rw [quot] at hd
  rw [Nat.mul_assoc,Nat.mul_assoc,quot]
  exact Nat.le_trans hd (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_double
#print axioms A211384Rounding.Prior.span_even_lanes
