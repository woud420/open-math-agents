import A211384Track22GridLaneSupport

/-!
# A required increase in the short overlapping interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem lane_partial (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hc : OddSupport r s t x)
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x)))))
    (hu : a (r*(s*(t*x))-1)<2*Q 2 (r*(s*(t*x)))) (hl : 2<r) :
    a (r*(t*x))*a (s*(t*x))<2*Q 2 (r*(s*x))*a (2*(r*(t*x))) := by
  have hv := Nat.mul_pos (by omega : 0<t) hx
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<s) hv))
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<r) hv)))
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega) hx))))
    (lane_fee hr hs ht hx hc hm)
  have hj := Nat.mul_lt_mul_of_pos_right hl (Nat.mul_pos (by omega : 0<s) hv)
  have ht' := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ hh)
  have hi := Nat.lt_of_le_of_lt (term_mono (by omega : 2*(s*(t*x))≤r*(s*(t*x))-1)) ht'
  rw [←quot 2 (s*(t*x)),Nat.mul_assoc (Q 2 (s*(t*x))),Nat.mul_left_comm 2] at hi
  have hi' := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left hi)
    (positive (Nat.mul_pos (by omega : 0<r) hv))
  rw [←quot 2 (r*(t*x))]
  exact Nat.lt_of_lt_of_le hi' (Nat.le_of_eq (by ac_rfl))

theorem lane_fifteen (ht : 5<t) (hx : 0<x) (hc : OddSupport 3 5 t x)
    (hm : a (2*(15*(t*x)))=modulus (2*(15*(t*x))))
    (hu : a (15*(t*x)-1)<2*Q 2 (15*(t*x))) :
    a (3*(t*x))*a (5*(t*x))<2*Q 2 (15*x)*a (6*(t*x)) := by
  rw [show 15=3*5 by decide,Nat.mul_assoc 3 5] at hm hu
  rw [show 15=3*5 by decide,Nat.mul_assoc 3 5,show 6=2*3 by decide,Nat.mul_assoc 2 3]
  exact lane_partial (by decide) (by decide) (by omega) hx hc hm hu (by decide)

end A211384Rounding
#print axioms A211384Rounding.lane_partial
#print axioms A211384Rounding.lane_fifteen
