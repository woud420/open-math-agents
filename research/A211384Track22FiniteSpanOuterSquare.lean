import A211384Track22FiniteSpanOuterSteps

/-!
# A quadratic restriction on the last prime relative to the first
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_outer_square (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u)
    (hc : SpanFive p r s t u x) (heq : d=p*(r*(s*(t*(u*x))))) (hn : d≤n)
    (hf : 14*(p*p)≤u) :
    a (r*(s*(t*x)))*modulus d≤a (d-1)^2 := by
  by_cases h₀ : p*t≤u
  · exact h.span_outer hp hr hs ht hx hl hi hj hk hu hc heq hn h₀
  subst d
  have hp' := odd_prime_not_even hp hl
  have hr' := odd_prime_not_even hr (by omega)
  have hs' := odd_prime_not_even hs (by omega)
  have hy := Nat.mul_pos (by omega : 0<u) hx
  have hz := Nat.lt_of_lt_of_le hs.large
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega : 0<t) hy))
  have hv := Nat.mul_pos (by omega : 0<r) (by omega : 0<s*(t*(u*x)))
  have hw := Nat.mul_le_mul_right (r*(s*(t*(u*x)))) hl
  have ht' : 14*p≤t := by
    rw [Nat.mul_left_comm 14 p] at hf
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hf (by omega : u<p*t)))
  obtain ⟨k,hk',h₁,h₂⟩ := span_outer_universal hl ht' hf
  obtain ⟨l,j,m,hl',h₃,hj',ha,hb,hm,h₄,h₅⟩ :=
    span_outer_universal_fit hl (by omega : 5≤r) (by omega : 7≤s) hs' h₂
  have h₆ := h.span_outer_steps hp hr.large hs.large (by omega : 0<t) (by omega : 0<u)
    hx hl hl' hj' hk' hm h₁ h₃ h₄ h₅
    (by omega : p*(r*(s*(t*(u*x))))≤p*(r*(s*(t*(u*x))))-1+1) (by omega)
  have h₇ := h.span_third hl (by omega : 0<r) hr' hz hj' ha hb
    (by omega : p*(r*(s*(t*(u*x))))≤2*(p*(r*(s*(t*(u*x))))-1)) (by omega)
  have h₈ := span_delete_five hp hr.large hs.large ht.large (by omega) hx hc
  unfold spanFee at h₈
  rw [Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₈)
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_right
      (Q p (r*(t*(u*x)))*Q p (r*(s*(u*x)))*Q p (r*(s*(t*x)))*a (r*(s*(t*x)))) h₇) ?_)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h₆)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_outer_square
