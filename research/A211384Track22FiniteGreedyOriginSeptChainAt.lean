import A211384Track22FiniteGreedyOriginSeptChainFloor

/-!
# The quotient from twice the previous index to the sevenfold index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_sept_chain (h : Peak 7 7 z) (hz : 27≤z)
    (ha : a (z-1)^3<36*a z) :
    a (2*(z-1))*a (z-1)^6<36^3*a (7*z) := by
  let w := z-1
  have hw : 26≤w := by unfold w;omega
  have ht : z=w+1 := by unfold w;omega
  have hx : a (7*7*z)*a z<a (7*z)^2 := by
    have h₁ := Nat.mul_lt_mul_of_pos_right
      ((value_top (by decide) (by omega)).mp h.loss) (positive (by omega : 0<z))
    unfold value at h₁
    rwa [Nat.mul_right_comm (Q 7 z),quot,←Nat.pow_two (a (7*z))] at h₁
  have hh := h.before.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<(7*z+2)/3) (.inl (by decide)) (by omega)
  have hp := term_mono (by omega : 7*z≤3*((7*z+2)/3))
  have hm := h.before.product (by decide : 0<2) (by decide : 0<23)
    (by omega : 1<w) (.inr (by decide)) (by omega)
  have hb := h.before.origin_sept_chain (by omega : 10≤w) (by omega)
  apply origin_sept_merge (V:=a (5*((9*w+1)/2))) (T:=a (3*w)) (positive (by omega))
    (term_mono (by omega)) hx _ _ _ ha
  · rw [Nat.pow_two]
    exact le_trans (Nat.mul_le_mul hp hp)
      (le_trans hh (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))))
  · exact le_trans hb (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (term_mono (by omega)) _))
  exact le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 5*((9*w+1)/2)≤23*w)))
    (le_trans hm (Nat.mul_le_mul_right _ (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_sept_chain
