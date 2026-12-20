import A211384Track22FiniteTieFarSpecial

/-!
# Weighted even moduli outside the four smallest primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_fee (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hr : IsPrime r) (hs : IsPrime s) (hu : IsPrime u)
    (hf : 3≤r) (hi : r<s) (hj : s<u) (hv : 11≤u) (hy : 0<y)
    (hn : 5*(t*x)<n) (hl : 5*(t*x)<2*(r*(s*(u*y)))) (hd : 2*(r*(s*(u*y)))≤6*(t*x)) :
    Q 2 (s*(u*y))*Q 2 (r*(u*y))*Q 2 (r*(s*y))*(Q 2 (15*x)*(2*(r*(s*(u*y)))))≤
      a (5*(t*x)) := by
  by_cases he : r≠3 ∨ s≠5
  · exact h.tie_fifteen_odd ht hx hr hs hu hf hi hj hv hy hn hl hd he
  obtain ⟨rfl,rfl⟩ := (by omega : r=3 ∧ s=5)
  have ha := h.tie_fifteen_special ht hx hv hy hn (by omega) (by omega)
  have hb := h.five_pair (by decide : 1<3) (by decide : 3<5)
    (Nat.mul_pos (by omega : 0<u) hy)
    (by have := Nat.mul_le_mul hv hy;omega : 4*(5*(u*y))+6≤5*(t*x)) (by omega) hn
  rw [Nat.mul_assoc (Q .. * _),show 3*(5*y)=15*y by omega,
    show 2*(3*(5*(u*y)))=30*(u*y) by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha) hb

theorem Prior.tie_fifteen_even (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hr : IsPrime r) (hs : IsPrime s) (hu : IsPrime u)
    (hf : 3≤r) (hi : r<s) (hj : s<u) (hv : 11≤u) (hy : 0<y)
    (hc : OddSupport r s u y) (hn : 5*(t*x)<n)
    (hl : 5*(t*x)<2*(r*(s*(u*y)))) (hd : 2*(r*(s*(u*y)))≤6*(t*x)) :
    Q 2 (15*x)*(2*(r*(s*(u*y))))*modulus (2*(r*(s*(u*y))))≤
      a (3*(t*x))*a (5*(t*x)) := by
  have hh := h.tie_fifteen_fee ht hx hr hs hu hf hi hj hv hy hn hl hd
  have ha := Nat.le_trans (Nat.mul_le_mul_right _ (span_fee hr.large hs.large hu.large hy hc)) hh
  rw [←pitch (by decide : 1<2) (by omega)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul
    (term_mono (by omega)) ha)

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_fee
#print axioms A211384Rounding.Prior.tie_fifteen_even
