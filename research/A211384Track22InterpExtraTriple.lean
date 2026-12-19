import A211384Track22InterpExtraInherit

/-!
# The endpoint bound from the two smaller mixed quotients
-/
namespace A211384Rounding

variable {r s q t x n k i : Nat}

theorem interp_extra_h_pos (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    0<H r s x := by
  have hv := Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hx)
  have hu := lt_index hr (by omega : 0<s*x)
  apply Nat.pos_of_mul_pos_right (b:=L r s x)
  rw [H,Nat.div_mul_cancel (Nat.dvd_trans (pair_mod hr hs hx)
    (modulus_dvd (by rw [Nat.mul_assoc];omega))),Nat.mul_assoc]
  exact positive (by omega)

theorem Peak.interp_extra_triple (h : Peak 2 q (r*(s*(t*x)))) (hr : IsPrime r)
    (hs : IsPrime s) (ht : IsPrime t) (hx : 0<x) (hg : 100≤r) (hl : r<s)
    (hc : ThreePrimesOnly r s t x) (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x)))))
    (hb : (k*InterpBill q r s x)^6 ≤ (InterpGain q r s (t*x))^6*Q 2 (t*x)) :
    k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  have hq := h.pair.right
  have hq' := hq.large
  have ho := h.pair.odd
  have ht' := Nat.lt_of_lt_of_le ht.large (Nat.le_mul_of_pos_right _ hx)
  have hw := interp_extra_inherit hr hs ht hx hq hc hz hm
  have hu := Nat.mul_pos (interp_extra_h_pos hr.large hs.large hx)
    (interp_extra_h_pos hr.large hs.large (Nat.mul_pos (by omega : 0<q) hx))
  apply h.before.interp_extra_gain ht' hg hl (odd_prime_not_even hq (by omega))
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hw)) _) hb

theorem Peak.interp_extra_fixed (h : Peak 2 q (r*(s*(t*x)))) (hr : IsPrime r)
    (hs : IsPrime s) (ht : IsPrime t) (hx : 0<x) (hg : 100≤r) (hl : r<s)
    (hc : ThreePrimesOnly r s t x) (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x)))))
    (hb : (k*InterpBill q r s x)^6 ≤ Q 2 (t*x)) :
    k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  have hq := h.pair.right.large
  have ht' := Nat.lt_of_lt_of_le ht.large (Nat.le_mul_of_pos_right _ hx)
  have ha := Nat.le_mul_of_pos_left (t*x) (by omega : 0<q)
  have hv : 0<InterpGain q r s (t*x) := Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega)))
    (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega)))
  exact h.interp_extra_triple hr hs ht hx hg hl hc hz hm
    (Nat.le_trans hb (Nat.le_mul_of_pos_left _ (Nat.pow_pos hv)))

end A211384Rounding
#print axioms A211384Rounding.interp_extra_h_pos
#print axioms A211384Rounding.Peak.interp_extra_triple
#print axioms A211384Rounding.Peak.interp_extra_fixed
