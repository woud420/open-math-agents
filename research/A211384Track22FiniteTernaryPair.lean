import A211384Track22FiniteTernarySeven

/-!
# Two coupled comparisons at the odd support three, five, eleven, thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.ternary_pair (h : Prior n) (hx : 0<x)
    (he : 5*(2145*x)≤6*v) (hn : v<n) :
    (Q 3 (55*x)*Q 3 (65*x)*Q 3 (143*x))^2*(a (55*x)*a (65*x)*a (143*x)) ≤
      (a v)^2*a (147*x) := by
  have pair {k : Nat} (hk : 1<k) (hl : 9*k<n) :
      Q 3 k ^2 * a k ≤ a (9*k) := by
    have ha := h.product (by decide : 0<3) (by decide : 0<3) hk (.inl (by decide))
      (by omega)
    rw [←quot 3 k,Nat.mul_mul_mul_comm,←Nat.pow_two,show 3*(3*k)=9*k by omega] at ha
    exact Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc];exact ha) (positive (by omega))
  have h₁ := h.product (by decide : 0<3) (by decide : 0<4) (by omega : 1<143*x)
    (.inl (by decide)) (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (pair (by omega : 1<55*x) (by omega))
      (term_mono (by omega : 9*(55*x)≤4*(143*x)))))
    (Nat.le_trans h₁ (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(4*(143*x))≤v))))
  rw [←quot 3 (143*x),Nat.mul_right_comm] at ha
  have ha' := Nat.le_of_mul_le_mul_right ha (positive (by omega))
  have h₂ := h.product (by decide : 0<3) (by decide : 0<4) (by omega : 1<147*x)
    (.inl (by decide)) (by omega)
  have hb := Nat.le_trans (Nat.mul_le_mul
      (term_mono (by omega : 3*(143*x)≤3*(147*x)))
      (Nat.le_trans (pair (by omega : 1<65*x) (by omega)) (term_mono (by omega : 9*(65*x)≤4*(147*x)))))
    (Nat.le_trans h₂ (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(4*(147*x))≤v))))
  rw [←quot 3 (143*x)] at hb
  rw [Nat.pow_two,Nat.pow_two]
  rw [Nat.pow_two] at ha' hb
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul ha' hb) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.ternary_pair
