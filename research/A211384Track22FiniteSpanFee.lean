import A211384Track22FiniteSpanSupportFive

/-!
# A bound for three deletion quotients before considering the remaining primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_fee_high (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t)
    (heq : d=p*(r*(s*(t*x)))) (hn : d≤n) :
    a (r*(s*x))*spanFee p r s t x≤a (d-1)^2 := by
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
    rw [←quot p (s*(t*x)),←quot p (r*(t*x))] at ht₁
    rw [←quot p (r*(s*x))] at ht₂
    unfold spanFee
    have hz := Nat.mul_pos (by omega : 0<t) hx
    apply Nat.le_of_mul_le_mul_right _
      (positive (Nat.mul_pos (by omega : 0<r) hz))
    apply Nat.le_of_mul_le_mul_right _
      (positive (Nat.mul_pos (by omega : 0<s) hz))
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul ht₁ ht₂) (Nat.le_of_eq (by ac_rfl)))
  by_cases he : p=3
  · subst p
    have := lane_small_prime hr (by omega)
    obtain ⟨k,m,hm⟩ := ternary_fit (by omega) hj hk (.inl (by omega))
    have ht₁ := h.ternary_lane (by omega) (by omega) (by omega) hx
      (by omega : 3*(r*(s*(t*x)))-1<n) (by omega) hm
    unfold spanFee
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_le_mul ht₁ (term_mono (by omega : r*(s*(t*x))≤3*(r*(s*(t*x)))-1)))
  have hy := Nat.mul_pos (by omega : 0<t) hx
  have hz := Nat.lt_of_lt_of_le hs.large (Nat.le_mul_of_pos_right _ hy)
  obtain ⟨j,m,hj',ha',hb',hm,h₂,h₃⟩ := span_wide_fit (by omega : 5≤p) (by omega) hj
  have h₄ := h.span_wide_steps hp hr.large hs.large (by omega) hx hl hj' (by omega) hm
    (Nat.mul_le_mul_left p (Nat.le_of_lt hk)) h₂ h₃
    (by omega : p*(r*(s*(t*x)))≤p*(r*(s*(t*x)))-1+1) (by omega)
  have h₅ := h.span_third hl (by omega) hr' hz
    hj' ha' hb' (by omega : p*(r*(s*(t*x)))≤2*(p*(r*(s*(t*x)))-1)) (by omega)
  unfold spanFee
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_right
      (Q p (r*(t*x))*Q p (r*(s*x))*a (r*(s*x))) h₅) ?_)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h₄)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_fee_high
