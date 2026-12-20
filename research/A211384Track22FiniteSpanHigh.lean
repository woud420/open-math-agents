import A211384Track22FiniteSpanWideSteps

/-!
# The full four-odd-prime pointwise bound
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_high (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t)
    (hc : SpanSupport p r s t x) (heq : d=p*(r*(s*(t*x)))) (hn : d≤n) :
    a (r*(s*x))*modulus d≤a (d-1)^2 := by
  subst d
  have hp' := odd_prime_not_even hp hl
  have hr' := odd_prime_not_even hr (by omega)
  have hs' := odd_prime_not_even hs (by omega)
  have ht' := odd_prime_not_even ht (by omega)
  have hh := Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 5≤r)
    (Nat.mul_le_mul (by omega : 7≤s) (Nat.mul_le_mul (by omega : 9≤t) hx)))
  rw [Nat.pow_two]
  by_cases ha : r≤4*(p-1)
  · have hu := Nat.mul_le_mul_left (p-1) (by omega : r+4≤t)
    rw [Nat.mul_add,Nat.mul_comm _ 4] at hu
    have hv : p*r≤(p-1)*t := by rw [Nat.sub_mul,Nat.one_mul] at hu;omega
    have ht₁ := h.span_middle hl (by omega : p+2≤r) (by omega) hk hs' hx hn
    have ht₂ := h.span_edge hl hi hj (by omega) ht' hx hv hn
    have ht₃ := span_lcm hp hr.large hs.large ht.large hx hc
    simp only [Nat.mul_assoc] at ht₃
    have hz := Nat.mul_pos (by omega : 0<t) hx
    apply Nat.le_of_mul_le_mul_right _
      (positive (Nat.mul_pos (by omega : 0<r) hz))
    apply Nat.le_of_mul_le_mul_right _
      (positive (Nat.mul_pos (by omega : 0<s) hz))
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ht₃
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
        (Nat.le_trans (Nat.mul_le_mul ht₁ ht₂) (Nat.le_of_eq (by ac_rfl)))))
  by_cases he : p=3
  · subst p
    have := lane_small_prime hr (by omega)
    obtain ⟨k,m,hm⟩ := ternary_fit (by omega) hj hk (.inl (by omega))
    exact h.ternary_cost (by omega) (by omega) (by omega) hx (by omega)
      (by omega) (by omega) hc hm (Nat.le_refl _)
  exact h.span_wide hp hr hs hx hi hj hk hl hc (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_high
