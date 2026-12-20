import A211384Track22FiniteTieLane

/-!
# A comparison across two odd deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_lane_pair (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hl : 3≤r) (hi : r<s) (hj : s<t) (hx : 0<x)
    (hc : OddSupport r s t x) (hn : r*(s*(t*x))<n)
    (hm : a (2*(r*(s*(t*x))))=modulus (2*(r*(s*(t*x)))))
    (hu : a (r*(s*(t*x))-1)<2*Q 2 (r*(s*(t*x))))
    (ha : 1<j) (hb : 2*(r*(t*x))≤3*j) (hd : 2*(s*(t*x))≤4*j) (hk : j≤r*(t*x))
    (hv : 3*(4*j)<r*(s*(t*x))) :
    a (s*(t*x))<2*Q 2 (r*(s*x)) := by
  have hw := h.product (by decide : 0<3) (by decide : 0<4) ha (.inl (by decide))
    (by omega)
  have he := Nat.le_trans (Nat.mul_le_mul (term_mono hb) (term_mono hd))
    (Nat.le_trans hw (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(4*j)≤r*(s*(t*x))-1))))
  rw [←quot 2 (s*(t*x)),←quot 2 (r*(t*x))] at he
  have ht' := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<t) hx)))
    (q_pos (by decide) (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<t) hx))))
    (q_pos (by decide) (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hx))))
    (lane_fee hr.large hs.large ht.large hx hc hm)
  have hh := Nat.lt_of_le_of_lt he (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left 2 ht')) (positive (by omega)))
  have hh' : a (r*(t*x))*a (s*(t*x)) < 2*Q 2 (r*(s*x))*a j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 (s*(t*x))*Q 2 (r*(t*x)))
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le hh
      (Nat.le_of_eq (by ac_rfl)))
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hk)) (Nat.le_of_eq (Nat.mul_comm ..))) hh')

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_lane_pair
