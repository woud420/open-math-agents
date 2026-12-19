import A211384Track22FiniteSpanClose

/-!
# Large separation of the least and greatest odd primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_six (h : Prior n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hi : p<r) (hj : r<s) (ht : s<t) (hl : 5≤p)
    (hc : SpanSupport p r s t x) (hd : p*(r*(s*(t*x)))≤2*u)
    (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n)
    (hw : SpanPay n (p*(r*(s*(t*x)))) w)
    (hf : 6*p≤t) (hg : 11≤r) :
    w*modulus (p*(r*(s*(t*x))))≤a u*a v := by
  have hr' := odd_prime_not_even hr (by omega)
  have hs' := odd_prime_not_even hs (by omega)
  obtain ⟨j,k,m,hm,h₁⟩ := span_fit_six hl hi hj hg (by omega) hf
  exact h.span_near hp hr hs hx hi hj ht (by omega) hc hd he hn hw hm h₁

theorem Prior.span_seven (h : Prior n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hi : p<r) (hj : r<s) (ht : s<t) (hl : 5≤p)
    (hc : SpanSupport p r s t x) (hd : p*(r*(s*(t*x)))≤2*u)
    (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n)
    (hw : SpanPay n (p*(r*(s*(t*x)))) w)
    (hf : 7*p≤t) :
    w*modulus (p*(r*(s*(t*x))))≤a u*a v := by
  have hg := lane_small_prime hr (by omega)
  by_cases hh : 11≤r
  · exact h.span_six hp hr hs hx hi hj ht hl hc hd he hn hw (by omega) hh
  have hu := Nat.mul_le_mul_left p (by omega : r≤7)
  rw [Nat.mul_comm p 7] at hu
  exact h.span_far hp hr hs hx hi hj (by omega) (by omega) hc hd he hn hw

theorem span_seven_uniform (w k : Nat) :
    ∃ m, ∀ n p r s t x u v, Prior n → IsPrime p → IsPrime r → IsPrime s →
      0<x → 5≤p → p<r → r<s → s<t → 7*p≤t → SpanSupport p r s t x →
      m≤p*(r*(s*(t*x))) → p*(r*(s*(t*x)))≤2*u → 5*(p*(r*(s*(t*x))))≤6*v → v<n →
      w*(p*(r*(s*(t*x))))^k*modulus (p*(r*(s*(t*x))))≤a u*a v := by
  obtain ⟨m,hm⟩ := span_pay_uniform w k
  exact ⟨m,fun n p r s t x u v h hp hr hs hx hl hi hj ht hf hc hh hd he hn=>
    h.span_seven hp hr hs hx hi hj ht hl hc hd he hn (hm n _ h hh) hf⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_six
#print axioms A211384Rounding.Prior.span_seven
#print axioms A211384Rounding.span_seven_uniform
