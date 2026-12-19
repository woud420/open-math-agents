import A211384Track22Residual

/-!
# An unchanged quotient forces growth on the opposite side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def lossDiv (p q z : Nat) := residual (Q p z) (Q p (q*z))

theorem Peak.big (h : Peak p q z) : 1<lossDiv p q z := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  exact residual_large (q_pos (by omega) (Nat.mul_pos (by omega) (by omega))) h.loss

theorem Peak.support (h : Peak p q (r*x)) (hr : IsPrime r) (ho : p≠2 ∨ r≠2)
    (hx : 1<x) (he : Q p x=Q p (r*x)) : lossDiv p q (r*x) ∣ Q r (q*x) := by
  have hh := h.chain hr ho hx
  have ha := h.pair.right.large
  have hd := cross_divides (p:=p) (r:=r) (by omega : 0<x) (by omega : 0<q)
  rw [show Q p (q*x)=Q p (r*x) by omega,Nat.mul_comm (Q p (q*(r*x)))] at hd
  exact (residual_spec (by have := h.loss;omega)).mpr hd

theorem remove_common (hv : 0<v) (he : v*c=t*b) (hd : d∣t) (hc : Nat.Coprime d c) :
    d ∣ residual v b := by
  apply hc.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left b hv)
  rw [←Nat.mul_assoc,Nat.mul_comm (Nat.gcd v b) (residual v b),residual_mul,
    he,Nat.mul_comm t b]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) hd

theorem Peak.opposite (h : Peak p q (r*x)) (hr : IsPrime r) (ho : p≠2 ∨ r≠2)
    (hx : 1<x) (he : Q p x=Q p (r*x)) (hc : Nat.Coprime (Q p x) (Q r x)) :
    lossDiv p q (r*x) ∣ residual (Q q (r*x)) (Q q x) := by
  have hq := h.pair.right.large
  have hz := h.base
  rw [he] at hc
  exact remove_common (q_pos (by omega) (by omega)) (ratio_swap (by omega))
    (h.support hr ho hx he) (coprime_sub (residual_dvd ..) hc)

theorem Peak.not_flat (h : Peak p q (r*x)) (hr : IsPrime r) (ho : p≠2 ∨ r≠2)
    (hx : 1<x) (he : Q p x=Q p (r*x)) (hc : Nat.Coprime (Q p x) (Q r x)) :
    ¬Q q (r*x) ∣ Q q x := by
  intro hd
  have hh := h.opposite hr ho hx he hc
  have hl := h.big
  have hv := h.symm.loss
  rw [residual,Nat.gcd_eq_left hd,Nat.div_self (by omega)] at hh
  have := Nat.eq_one_of_dvd_one hh
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.big
#print axioms A211384Rounding.Peak.support
#print axioms A211384Rounding.remove_common
#print axioms A211384Rounding.Peak.opposite
#print axioms A211384Rounding.Peak.not_flat
