import A211384Track22FiniteSpanFee

/-!
# Separating the largest prime at a five-prime index
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_outer (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hx : 0<x) (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u)
    (hc : SpanFive p r s t u x) (heq : d=p*(r*(s*(t*(u*x))))) (hn : d≤n)
    (hf : p*t≤u) :
    a (r*(s*(t*x)))*modulus d≤a (d-1)^2 := by
  have hy := Nat.mul_pos (by omega : 0<u) hx
  have ha := h.span_fee_high hp hr hs ht hy hl hi hj hk heq hn
  have hb := span_delete_five hp hr.large hs.large ht.large (by omega : 1<u) hx hc
  rw [←heq] at hb
  have hh := Nat.mul_le_mul_left r (Nat.mul_le_mul_left s (Nat.mul_le_mul_right x hf))
  rw [Nat.mul_assoc p t,Nat.mul_left_comm s p,Nat.mul_left_comm r p] at hh
  apply Nat.le_trans (Nat.mul_le_mul_left _ hb)
  rw [Nat.mul_comm (spanFee ..),←Nat.mul_assoc,Nat.mul_comm _ (Q p _),quot]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (term_mono hh)) ha

end A211384Rounding
#print axioms A211384Rounding.Prior.span_outer
