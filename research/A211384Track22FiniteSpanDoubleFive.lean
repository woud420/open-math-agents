import A211384Track22FiniteSpanDoubleRoom

/-!
# The binary high-slot obstruction cannot have exactly five odd prime factors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_double_five (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu' : t<u)
    (hc : SpanFive p r s t u x) (heq : d=p*(r*(s*(t*(u*x))))) (hn : d≤n)
    (he : a d=modulus d) (hf : a (2*d)=modulus (2*d)) :
    8*a (2*d) ≤ a (d-1)^3 := by
  have hp' := odd_prime_not_even hp hl
  have hr' := odd_prime_not_even hr (by omega)
  have hs' := odd_prime_not_even hs (by omega)
  have ht' := odd_prime_not_even ht (by omega)
  have ho := lane_small_prime hr (by omega)
  have ho' := lane_small_prime hs (by omega)
  have ho'' := lane_small_prime ht (by omega)
  have ha : p+6≤t ∧ 11≤t ∧ (p=5 → 13≤t) ∧ (p=7 → 17≤t) := by omega
  have hv := Nat.mul_pos (by omega : 0<u) hx
  have hw := Nat.mul_pos (by omega : 0<t) hx
  have h₁ := h.span_double_room hp hr ht hl hi (by omega) ha.1 ha.2.1
    ha.2.2.1 ha.2.2.2 (Nat.mul_pos (by omega : 0<s) hv)
    (by rw [heq,Nat.mul_left_comm t s]) hn
  have h₂ := h.span_double_room hp hs hu hl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Nat.mul_pos (by omega : 0<r) hw)
    (by rw [heq];ac_rfl) hn
  have h₃ := h.span_double_remains hl hr' hi hj (Nat.mul_pos (by omega : 0<t) hv) heq hn
  have h₄ := A211384Rounding.span_double_five hp hr.large hs.large ht.large hu.large hx hc heq he hf
  rw [Nat.mul_left_comm t s] at h₁
  rw [Nat.mul_left_comm u r,Nat.mul_left_comm u t,Nat.mul_left_comm s r] at h₂
  have h₆ : 8≤a (2*(r*(s*(u*x))))*a (2*(r*(s*(t*x)))) := by
    have hg := Nat.mul_le_mul (by omega : 5≤r) (Nat.mul_le_mul (by omega : 7≤s) hv)
    have hg' := Nat.mul_le_mul (by omega : 5≤r) (Nat.mul_le_mul (by omega : 7≤s) hw)
    have := above (by omega : 1<2*(r*(s*(u*x))))
    exact Nat.le_trans (by omega : 8≤a (2*(r*(s*(u*x)))))
      (Nat.le_mul_of_pos_right _ (positive (by omega)))
  apply Nat.le_trans (Nat.mul_le_mul h₆ h₄)
  unfold SpanDoubleCost
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_right (a (2*(r*(s*(t*(u*x)))))) (Nat.mul_le_mul h₁ h₂))
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h₃)))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_double_five
