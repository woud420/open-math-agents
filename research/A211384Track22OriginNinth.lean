import A211384Track22OriginFifteen

/-!
# The doubling intervals at a fifth and a ninth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_ninth (h : Prior n) (ht : 0<t) (hn : 45*t≤n)
    (hc : c≤a (5*t)) : c*(Q 2 (9*t)*Q 2 (5*t))≤a (45*t-1) := by
  have hh := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<6*t)
    (.inr (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<9*t))
  calc
    _ = (c*Q 2 (5*t))*(Q 2 (9*t)*a (9*t)) := by ac_rfl
    _ ≤ (a (5*t)*Q 2 (5*t))*(Q 2 (9*t)*a (9*t)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ ≤ a (2*(6*t))*a (3*(6*t)) := by
      rw [Nat.mul_comm (a (5*t)),quot,quot]
      exact Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))
    _ ≤ _ := Nat.le_trans hh (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_ninth
