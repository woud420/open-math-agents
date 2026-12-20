import A211384Track22FiniteTieOddResult

/-!
# Earlier doubling quotients for three odd factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_lane_drop (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hl : 3≤r) (hx : 0<x)
    (hc : OddSupport r s t x)
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x)))))
    (hu : a (r*(s*(t*x))-1)<2*Q 2 (r*(s*(t*x))))
    (hg : 2*r≤s) :
    a (r*(t*x))<2*Q 2 (r*(s*x)) := by
  have hh := lane_partial hr.large hs.large ht.large hx hc hm hu hl
  have hw := Nat.mul_le_mul_right (t*x) hg
  rw [Nat.mul_assoc] at hw
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (term_mono hw)))

theorem Prior.tie_lane_tall (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hl : 3≤r) (hj : s<t) (hx : 0<x)
    (hc : OddSupport r s t x) (hn : r*(s*(t*x))<n)
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x)))))
    (hu : a (r*(s*(t*x))-1)<2*Q 2 (r*(s*(t*x))))
    (ha : 4*(r*(t*x))+6≤s*(t*x)) (hb : 6*r≤t) : False := by
  have hh := lane_partial hr.large hs.large ht.large hx hc hm hu hl
  have hv := Nat.mul_pos (by omega : 0<r) hx
  have hw := Nat.mul_le_mul_right (s*x) hb
  rw [Nat.mul_assoc,Nat.mul_left_comm t s] at hw
  have hw' := Nat.mul_le_mul_right (s*(t*x)) hl
  have he := h.five_pair hs.large hj hv
    (by rw [Nat.mul_left_comm t r];exact ha : 4*(t*(r*x))+6≤s*(t*x))
    (by rw [Nat.mul_left_comm s r];exact hw) (by omega)
  rw [Nat.mul_left_comm t r,Nat.mul_left_comm s r] at he
  rw [←quot 2 (r*(t*x)),←Nat.mul_assoc (2*Q ..)] at hh
  have hd := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (Nat.le_of_eq (Nat.mul_comm ..)) hh)
  have hp := Nat.mul_le_mul_left (Q 2 (r*(s*x))*Q 2 (r*(t*x))) (Nat.le_trans
    (by decide : 2≤a 2) (term_mono (by have := Nat.mul_le_mul hs.large hv;rw [Nat.mul_left_comm];omega : 2≤r*(s*x))))
  rw [Nat.mul_comm (Q 2 (r*(s*x))) (Q 2 (r*(t*x)))] at hp
  apply Nat.not_lt_of_ge (Nat.le_trans hp he)
  exact Nat.lt_of_lt_of_le hd (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.tie_lane_drop
#print axioms A211384Rounding.Prior.tie_lane_tall
