import A211384Track22RecoverScalePaid

/-!
# Propagation of the slow interval below two thirds of the base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem SlowLoss.shore_base (h : SlowLoss n z q) (hr : 2 < r)
    (hs : 3*r ≤ 2*z) (he : 4*z^2 < (3*q+1)*r) : a z < 4*a r := by
  have hz := h.high
  have hw := h.wide
  have hn := h.first.binary.1
  have hj := h.first.box.2
  have ha := (h.first.previous (by omega : 1 < r) (by omega : 2*r ≤ 2*z)
    hs (by omega : 3*q < n) (by rwa [show 2*z*(2*z)=4*z^2 by ring])).resolve_right
      (by omega)
  have hb := (h.first.slow_charge h.prime (by omega) (by omega) h.drop).2.2.2.2
  have hc := (term_mono (by omega : q ≤ 3*z)).trans_lt
    (h.first.slow_middle h.prime (by omega) hw h.drop)
  have hd : a (3*q) ≤ 4*Q 2 z*a (2*z) := by
    rw [←quot]
    exact (Nat.mul_le_mul hb hc.le).trans_eq (by ring)
  have hf := ha.trans_le (Nat.mul_le_mul_right _ hd)
  apply Nat.lt_of_mul_lt_mul_left (a:=a (2*z))
  apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 z)
  calc
    _ = a (2*z)*(Q 2 z*a z) := by ac_rfl
    _ < 4*Q 2 z*a (2*z)*a r := by rwa [quot]
    _ = _ := by ring

theorem SlowLoss.shore_square (h : SlowLoss n z q)
    (hb : 2 < b) (hl : 9*b ≤ 2*z) (he : 4*z^2 < (3*q+1)*(3*b)) :
    a z*a z < 16*a (9*b)*a b := by
  have hv := h.shore_base (by omega : 2 < 3*b) (by omega) he
  have hn := h.first.floor
  have hh := (h.first.previous (by omega : 1 < b) (by omega : 2*b ≤ 3*b)
    (le_refl _) (by omega : 9*b < n)
    (by nlinarith : 3*b*(3*b)<(9*b+1)*b)).resolve_right (by omega)
  exact (Nat.mul_lt_mul_of_lt_of_lt hv hv).trans_le
    ((by ring : 4*a (3*b)*(4*a (3*b)) = 16*(a (3*b)*a (3*b))).le.trans
      ((Nat.mul_le_mul_left 16 hh.le).trans_eq (by ring)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.SlowLoss.shore_base
#print axioms A211384Rounding.LastFall.SlowLoss.shore_square
