import A211384Track22FiniteCornerEven

/-!
# Every four-prime modulus is too small in the earlier interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_bound (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : p<r) (hj : r<s) (hk : s<t) (hx : 0<x) (hc : SpanSupport p r s t x)
    (hd : p*(r*(s*(t*x)))≤420*y) (hn : 420*y<n) :
    8*(p*(r*(s*(t*x))))*modulus (p*(r*(s*(t*x))))≤a (231*y)*a (165*y)*a (105*y) := by
  have hl := hp.large
  have hf := lane_small_prime hs (by omega)
  have hu := Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<t) hx)
  apply Nat.le_of_mul_le_mul_right _ (positive hu)
  apply Nat.le_trans (corner_lcm hp hi hj hk (by omega) hx hc)
  by_cases he : p=2
  · subst p
    have hb := h.corner_even hr hs ht hi hj hk hx hd hn
    have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤231*y)) hb
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  by_cases hh : p<7
  · have hb := h.corner_small hp hr hs ht (by omega) hh hi hj hk hx hd hn
    have hv := Nat.mul_le_mul_right (r*(s*(t*x))) (by omega : 3≤p)
    have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤165*y)) hb
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  have hb := h.corner_three_fit hp hr (by omega) hi hj hk hx hd hn
  have hv := Nat.mul_le_mul_right (r*(s*(t*x))) (by omega : 4≤p)
  have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤105*y)) hb
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_bound
