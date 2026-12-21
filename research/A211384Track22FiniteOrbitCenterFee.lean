import A211384Track22FiniteOrbitCenterTotal
import A211384Track22FiniteCofacePrice

/-!
# Cancelling the base gcd from the slot test at a deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_trim_identity (hp : 0<p) (hr : 0<r) (hx : 0<x) :
    faceTrim p (r*x) x*Q r x=Q r (p*x)*G p r x := by
  have hz := Nat.mul_pos hr hx
  have ht := face_trim_mul hp hz (Nat.dvd_mul_left x r)
  rw [coface_free_eq hp hx] at ht
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos (residual_dvd (Q p x) (Q r x))
    (q_pos hp hx))
  rw [Nat.mul_right_comm,ht,Nat.mul_assoc (Q r _),Nat.mul_comm (G ..),G,residual_mul]
  exact ratio_swap hx

theorem Peak.orbit_center_fee (h : Peak p q (r*x)) (hr : 1<r) (hx : 1<x) :
    slots p q (r*x)*Q r x<Q r (p*x)*G p r (q*x) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hv := Nat.zero_lt_of_lt hx
  have ht := Nat.mul_lt_mul_of_pos_right (face_before_price h hr hx)
    (q_pos (Nat.zero_lt_of_lt hr) hv)
  rw [Nat.mul_right_comm,Nat.mul_right_comm (faceTrim ..),orbit_trim_identity hp
    (Nat.zero_lt_of_lt hr) hv,Nat.mul_right_comm (Q r _)] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

end A211384Rounding
#print axioms A211384Rounding.orbit_trim_identity
#print axioms A211384Rounding.Peak.orbit_center_fee
