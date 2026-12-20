import A211384Track22FiniteSpanWindowFiveOddPeak

/-!
# A ternary comparison at even bases outside the two smallest families
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j : Nat}

theorem Prior.span_third_triple (h : Prior n) (hv : 100≤v) (hn : 3*v≤n)
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (ha : 3<r) (hb : r<s) (hc : s<t) (hi : 2*v=r*i) (hj : 2*v=s*j) (hk : 2*v=t*k)
    (ho : j< i) (hv' : 2∣v) (hf : ¬2310∣3*v) (hg : ¬2730∣3*v) :
    a (3*i)*a (3*j)*a (3*k)≤a (3*v-1)*a (v/2)*a i := by
  have h₁ := lane_small_prime hr ha
  have h₂ := lane_small_prime hs (by omega)
  have h₃ := lane_small_prime ht (by omega)
  have h₄ := Nat.mul_le_mul_right i (by omega : 5≤r)
  have h₅ := Nat.mul_le_mul_right j (by omega : 7≤s)
  have h₆ := span_window_five_aux (by omega) hi hj hs (by omega) hb (by omega)
  by_cases he : s=7
  · obtain ⟨rfl,rfl⟩ : r=5 ∧ s=7 := by omega
    have h₇ : 17≤t := by
      by_contra! h₈
      rcases (by omega : t=11 ∨ t=13) with rfl|rfl <;> omega
    have h₈ := Nat.mul_le_mul_right k h₇
    exact Nat.mul_le_mul (h.span_odd_pair (.inl rfl) hv hn hr hs ha hb hi hj)
      (term_mono (by omega))
  have h₇ := Nat.mul_le_mul_right k (by omega : 13≤t)
  have h₈ := Nat.mul_le_mul_right j (by omega : 11≤s)
  have h₉ : a (3*i)*a (3*j)≤a (3*v-1)*a i := by
    by_cases he' : 11≤r
    · have := Nat.mul_le_mul_right i he'
      have hx := h.product (by decide : 0<3) (by decide : 0<3)
        (by omega : 1< i) (.inl (by decide)) (by omega)
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 3*j≤3*i)))
        (Nat.le_trans hx (Nat.mul_le_mul_right _ (term_mono (by omega))))
    have hh := span_room_le (by omega : 0<r) hi hj (by omega : 3*r≤2*s)
    have hx := h.product (by decide : 0<3) (by decide : 0<2)
      (by omega : 1< i) (.inl (by decide)) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hh))
      (Nat.le_trans hx (Nat.mul_le_mul_right _ (term_mono (by omega))))
  rw [Nat.mul_right_comm (a (3*v-1))]
  exact Nat.mul_le_mul h₉ (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_third_triple
