import A211384Track22FiniteSpanCorners

/-!
# Strict descent for four odd primes starting at five or seven
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_local (h : Prior n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x) (hi : p<r) (hj : r<s) (hk : s<t)
    (hl : p=5 ∨ p=7) (hc : SpanSupport p r s t x) (heq : d=p*(r*(s*(t*x))))
    (hd : d≤2*u) (he : 5*d≤6*v) (hn : v<n)
    (hu : a u*a v<w*modulus d) (hw : ThirdRange n d (w^2*d^3) 900)
    (hy : 92100≤d) (hb : SpanPay n d w) :
    SmallerFour n d (w^2*d^3) := by
  subst d
  have hf : t<7*p := Nat.lt_of_not_ge fun hv=> Nat.not_lt_of_ge
    (h.span_seven hp hr hs hx hi hj hk (by omega) hc hd he hn hb hv) hu
  have hh : 11≤r → t<6*p := fun hu' => Nat.lt_of_not_ge fun hv=> Nat.not_lt_of_ge
    (h.span_six hp hr hs hx hi hj hk (by omega) hc hd he hn hb hv hu') hu
  have hp' := lane_small_prime hr (by omega)
  have h₁ := lane_small_prime hs (by omega)
  have h₂ : 7≤r := by omega
  have h₃ : 11≤s := by omega
  have h₄ := Nat.mul_le_mul_right x (Nat.mul_le_mul h₂ h₃)
  have h₅ := Nat.le_mul_of_pos_right (r*s) hx
  have h₆ := Nat.le_mul_of_pos_right r (by omega : 0<s)
  have h₇ : p*(r*(s*(t*x)))≤(r*s*x)^3 := by
    rw [show p*(r*(s*(t*x)))=p*t*(r*s*x) by ac_rfl,Nat.pow_succ,Nat.pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  by_cases hp₁ : p=7 ∧ r=11 ∧ s=13 ∧ t≤23
  · obtain ⟨rfl,rfl,rfl,ht'⟩ := hp₁
    have := span_small_prime ht (by omega) (by omega)
    have h₁ : 5≤x := by
      have := Nat.mul_le_mul_right x ht'
      omega
    exact h.span_close_seven hp h₁ (by omega) hc rfl hd he hn hu hw
  have hm : SpanPlan p r s t := by
    rcases hl with rfl|rfl
    · exact span_five_plan hr hs ht hi hj hk (by omega) hh
    exact span_seven_plan hr hs ht hi hj hk (hh (by omega)) (by omega)
  exact h.span_plan hp hr.large hs.large ht.large hx hm hc rfl hd he hn hu hw h₇ (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_local
