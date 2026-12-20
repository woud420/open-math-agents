import A211384Track22FiniteSpanBucketAll

/-!
# Every column has a large product of multipliers
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_bucket_power (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : 0<u)
    (hc : SpanFive p r s t u x) (heq : d=p*(r*(s*(t*(u*x))))) (hn : d≤n)
    (he : d=u^k*y) (hm : ¬u∣y) (hh : a (d-1)^2<4*modulus d) :
    a (r*(s*(u*x)))<4*spanBucketCost u y k := by
  have hv := span_bucket hp hc
  have hz := Nat.mul_pos hu hx
  have hy := Nat.mul_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<t) hz)))
  rw [←heq,he] at hv hy
  have hy' := Nat.pos_of_mul_pos_left hy
  exact h.span_bucket_bound hp hr hs ht hz hl hi hj hk heq hn
    (span_bucket_cost_pos hu hy') (by rw [he];exact hv.all hu hy' hm) hh

theorem Prior.span_bucket_once (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : 0<u)
    (hc : SpanFive p r s t u x) (heq : d=p*(r*(s*(t*(u*x))))) (hn : d≤n)
    (hm : ¬u∣p*(r*(s*(t*x)))) (hh : a (d-1)^2<4*modulus d) :
    a (r*(s*(u*x)))<4*multiplier (p*(r*(s*(t*x)))) := by
  have hv := h.span_bucket_power hp hr hs ht hx hl hi hj hk hu hc heq hn
    (by rw [heq,Nat.pow_one];ac_rfl : d=u^1*(p*(r*(s*(t*x))))) hm hh
  rwa [spanBucketCost,spanBucketCost,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at hv

theorem Prior.span_bucket_repeat (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : 0<u)
    (hc : SpanFive p r s t u (u*x)) (heq : d=p*(r*(s*(t*(u*(u*x)))))) (hn : d≤n)
    (hh : a (d-1)^2<4*modulus d) :
    a (r*(s*(u*(u*x))))<4*(multiplier (p*(r*(s*(t*(u*x)))))*Q p (r*(s*(t*x)))) := by
  have hv := span_bucket hp hc
  rw [show p*(r*(s*(t*(u*(u*x)))))=u*(u*(p*(r*(s*(t*x))))) by ac_rfl] at hv
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<t) hx))
  have h₁ := Nat.mul_pos hu (Nat.mul_pos (by omega : 0<p) hz)
  have h₂ := hv.single (v:=Q p (r*(s*(t*x)))) hu h₁ (by
    intro y he
    rw [←Nat.mul_left_cancel hu he,←quot p (r*(s*(t*x)))]
    apply Nat.mul_dvd_mul_left
    unfold spanFee
    exact Nat.dvd_trans (divides (by
      rw [show r*(s*(t*(u*(u*x))))=u*(u*(r*(s*(t*x)))) by ac_rfl]
      exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))) (Nat.dvd_mul_left ..))
  rw [show u*(u*(p*(r*(s*(t*x)))))=d by rw [heq];ac_rfl] at h₂
  rw [show p*(r*(s*(t*(u*x))))=u*(p*(r*(s*(t*x)))) by ac_rfl]
  exact h.span_bucket_bound hp hr hs ht (Nat.mul_pos hu (Nat.mul_pos hu hx))
    hl hi hj hk heq hn (Nat.mul_pos (mul_pos_of_step h₁) (q_pos (by omega) hz)) h₂ hh

end A211384Rounding
#print axioms A211384Rounding.Prior.span_bucket_power
#print axioms A211384Rounding.Prior.span_bucket_once
#print axioms A211384Rounding.Prior.span_bucket_repeat
