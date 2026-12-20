import A211384Track22FiniteSpanEvenFive
import A211384Track22FiniteFourThree

/-!
# Three large adjacent deletions at a common base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_even_sixty (h : Prior n) {j : Nat}
    (hn : 2*x≤n) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hr : 0<r) (hl : 41≤s) (hs : r<s) (ht : s<t) (hu : t<u)
    (hk' : 100≤k) (hm' : 0<m) (hv' : 100≤v) :
    a (4*k)*a (4*m)*a (4*v)≤a (2*x-1)*(a j*a k) := by
  have ha := h.span_even_partial hn hk hm (by omega) ht hk' hm'
    (e:=20) (.inr (.inr rfl))
  have hb := Nat.mul_le_mul_right k hl
  have hc := Nat.mul_le_mul_right v (by omega : 43≤u)
  have hd := h.span_cover (by decide : 0<21) (by decide : 0<4) (by decide)
    (by omega : 21<20*k) (by omega : 0<4*v)
    (span_room_le hr hj hk (by omega : 20*r≤21*s))
    (span_room_le hr hj hv (by omega : 4*r≤4*u))
    (by omega) (by omega) hn
  exact Nat.le_trans (Nat.mul_le_mul_right _ ha)
    (by rw [Nat.mul_right_comm,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hd)

theorem Prior.span_even_near_seven (h : Prior n) {j : Nat}
    (hn : 2*x≤n) (hj : x=7*j) (hm : x=t*m) (hv : x=u*v)
    (ht : 47≤t) (hu : t<u)
    (hj' : 100≤j) (hm' : 100≤m) (hv' : 0<v) :
    a (4*j)*(a (4*m)*a (4*v))≤a (2*x-1)*(a j*a m) := by
  have ha := h.span_even_partial hn hm hv (by omega) hu hm' hv'
    (e:=20) (.inr (.inr rfl))
  have hb := Nat.mul_le_mul_right m ht
  have hd := h.span_cover (by decide : 0<4) (by decide : 0<3) (by decide)
    (by omega : 4<4*j) (by omega : 0<20*m) (by omega : 4*j≤4*j) (by omega)
    (by omega) (by omega) hn
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha)
    (by rw [←Nat.mul_assoc,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hd)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_sixty
#print axioms A211384Rounding.Prior.span_even_near_seven
