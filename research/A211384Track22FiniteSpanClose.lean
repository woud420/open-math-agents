import A211384Track22FiniteSpanFit

/-!
# A clustered support is necessary for an odd four-prime obstruction
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_pay_near (hx : 0<x) (hi : p<r) (hj : r<s) (ht : t<p*r)
    (hw : SpanPay n (p*(r*(s*(t*x)))) w) (hn : r*(s*x)<n) :
    w≤a (r*(s*x)) := by
  have ha := Nat.le_mul_of_pos_right s hx
  have hb := Nat.le_mul_of_pos_right r (by omega : 0<s*x)
  have hy := Nat.le_mul_of_pos_left (s*x) (by omega : 0<r)
  apply hw.1.1 _ _ hn
  rw [show p*(r*(s*(t*x)))=p*t*(r*(s*x)) by ac_rfl]
  apply Nat.le_trans _ (Nat.pow_le_pow_left (by omega : r*(s*x)≤2*(r*(s*x))) 3)
  have hh := Nat.le_trans (Nat.le_of_lt ht) (Nat.le_trans
    (Nat.mul_le_mul (by omega : p≤s*x) (Nat.le_refl _)) (Nat.le_of_eq (Nat.mul_comm ..)))
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hh)

theorem Prior.span_near (h : Prior n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hi : p<r) (hj : r<s) (ht : s<t) (hl : 3≤p)
    (hc : SpanSupport p r s t x) (hd : p*(r*(s*(t*x)))≤2*u)
    (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n)
    (hw : SpanPay n (p*(r*(s*(t*x)))) w)
    {j : Nat} (hf : SpanFit p r s j k m) (h₁ : p*s≤k*t) :
    w*modulus (p*(r*(s*(t*x))))≤a u*a v := by
  by_cases hh : p*r≤t
  · exact h.span_far hp hr hs hx hi hj hh hl hc hd he hn hw
  have hy := Nat.mul_pos (by omega : 0<t) hx
  have hz := Nat.lt_of_lt_of_le hs.large (Nat.le_mul_of_pos_right _ hy)
  have hu := Nat.mul_pos (by omega : 0<r) (by omega : 0<s*(t*x))
  have ha := Nat.mul_le_mul_right (r*(s*(t*x))) hl
  have hb := Nat.mul_le_mul_left r (Nat.mul_le_mul_left s
    (Nat.le_mul_of_pos_left x (by omega : 0<t)))
  have hv := span_pay_near hx hi hj (by omega) hw (by omega)
  obtain ⟨hj',ha',hb',hk,hm,h₂,h₃⟩ := hf
  have h₄ := h.span_three_steps hp hr.large hs.large (by omega) hx hl hj' hk hm h₁ h₂ h₃ he hn
  have h₅ := h.span_third hl (by omega) (odd_prime_not_even hr (by omega)) hz
    hj' ha' hb' hd (by omega)
  have h₆ := span_delete hp hr.large hs.large (by omega) hx hc
  rw [←pitch hp.large hu]
  apply Nat.le_trans (Nat.mul_le_mul hv (Nat.mul_le_mul_right _ h₆))
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_right
      (Q p (r*(t*x))*Q p (r*(s*x))*a (r*(s*x))) h₅) ?_)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h₄)

end A211384Rounding
#print axioms A211384Rounding.span_pay_near
#print axioms A211384Rounding.Prior.span_near
