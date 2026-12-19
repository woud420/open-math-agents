import A211384Track22FiniteSpanPay

/-!
# A prime at least the product of the two smallest odd primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_far (h : Prior n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hi : p<r) (hj : r<s) (ht : p*r≤t) (hl : 3≤p)
    (hc : SpanSupport p r s t x) (hd : p*(r*(s*(t*x)))≤2*u)
    (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n)
    (hw : SpanPay n (p*(r*(s*(t*x)))) w) :
    w*modulus (p*(r*(s*(t*x))))≤a u*a v := by
  have ha := Nat.le_mul_of_pos_right p (by omega : 0<r)
  have hb := Nat.mul_le_mul_right (s*(t*x)) (Nat.le_trans hl ha)
  rw [Nat.mul_assoc p r] at hb
  have hh := span_pay_far (by omega : 0<p) (by omega) (by omega) hx hi hj ht hw (by omega)
  have hu := h.span_charge hp hr hs hx hi hj (by omega) hl hc hd he hn
  apply Nat.le_of_mul_le_mul_right _ (q_pos (by omega : 0<p)
    (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hx)))
  rw [Nat.mul_comm w,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh) hu

theorem span_far_uniform (w k : Nat) :
    ∃ m, ∀ n p r s t x u v, Prior n → IsPrime p → IsPrime r → IsPrime s →
      0<x → 3≤p → p<r → r<s → p*r≤t → SpanSupport p r s t x →
      m≤p*(r*(s*(t*x))) → p*(r*(s*(t*x)))≤2*u → 5*(p*(r*(s*(t*x))))≤6*v → v<n →
      w*(p*(r*(s*(t*x))))^k*modulus (p*(r*(s*(t*x))))≤a u*a v := by
  obtain ⟨m,hm⟩ := span_pay_uniform w k
  exact ⟨m,fun n p r s t x u v h hp hr hs hx hl hi hj ht hc hh hd he hn=>
    h.span_far hp hr hs hx hi hj ht hl hc hd he hn (hm n _ h hh)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_far
#print axioms A211384Rounding.span_far_uniform
