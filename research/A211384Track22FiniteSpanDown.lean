import A211384Track22FiniteSpanLocal

/-!
# Uniform descent through seven
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_down (h : Prior n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x) (hi : p<r) (hj : r<s) (hk : s<t)
    (hl : 3≤p) (hf : p<11) (hc : SpanSupport p r s t x) (heq : d=p*(r*(s*(t*x))))
    (hd : d≤2*u) (he : 5*d≤6*v) (hn : v<n)
    (hu : a u*a v<w*modulus d) (hw : ThirdRange n d (w^2*d^3) 900)
    (hy : 92100≤d) (hb : SpanPay n d w) :
    SmallerFour n d (w^2*d^3) := by
  by_cases hh : p=3
  · subst p
    exact h.ternary_descent hr hs ht hx hi hj hk hc heq hd he hn hb hw hu
  have := lane_small_prime hp (by omega)
  exact h.span_local hp hr hs ht hx hi hj hk (by omega) hc heq hd he hn hu hw hy hb

theorem span_down_uniform (w k : Nat) :
    ∃ m, ∀ n d p r s t x u v, Prior n → IsPrime p → IsPrime r → IsPrime s → IsPrime t →
      0<x → p<r → r<s → s<t → 3≤p → p<11 → SpanSupport p r s t x → d=p*(r*(s*(t*x))) →
      m≤d → d≤2*u → 5*d≤6*v → v<n → a u*a v<w*d^k*modulus d →
      SmallerFour n d (w^2*d^(k*2+3)) := by
  obtain ⟨m,hm⟩ := span_pay_uniform w k
  obtain ⟨l,hz⟩ := third_range_uniform (w^2) (k*2+3) 900
  refine ⟨m+l+92100,?_⟩
  intro n d p r s t x u v h hp hr hs ht hx hi hj hk hl hf hc heq hy hd he hn hu
  have hh := hz n d h (by omega)
  rw [Nat.pow_add,Nat.pow_mul,←Nat.mul_assoc,←Nat.mul_pow] at hh ⊢
  exact h.span_down hp hr hs ht hx hi hj hk hl hf hc heq hd he hn hu hh (by omega)
    (hm n d h (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_down
#print axioms A211384Rounding.span_down_uniform
