import A211384Track22FiniteOrbitCenterPower

/-!
# The factor dominates the part of the upper quotient missing from the deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_center_gap (h : Peak p p (r*x)) (hr : IsPrime r)
    (hx : 0<x) (hk : rungStretch r (k+1)≤p) :
    Q r (p*x)^k*a (r*x)≤a (p*x) := by
  have ho := h.pair.odd.elim id id
  have hp := h.pair.left.large
  have ha := h.orbit_center_power hr (.inl ho) hx hk
  have ht := Nat.mul_le_mul_right (a (r*x)) ha
  rw [Nat.pow_succ',quot p,Nat.mul_left_comm p r,←quot r (p*x),
    Nat.mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_left ht (q_pos (Nat.zero_lt_of_lt hr.large)
    (Nat.mul_pos (by omega) hx))

theorem Peak.orbit_center_free (h : Peak p p (r*x)) (hr : IsPrime r)
    (hx : 0<x) (hk : rungStretch r (k+1)≤p) :
    Q r (p*x)^k≤cofaceFree p (r*x) x := by
  have hz := h.base
  have hp := h.pair.left.large
  have ht := Nat.le_of_dvd (positive (by omega : 0<r*x))
    (Nat.gcd_dvd_right (a (p*x)) (a (r*x)))
  have hi := Nat.le_trans (Nat.mul_le_mul_left _ ht) (h.orbit_center_gap hr hx hk)
  apply Nat.le_of_mul_le_mul_right _
    (Nat.gcd_pos_of_pos_left (a (r*x)) (positive (Nat.mul_pos (by omega : 0<p) hx)))
  rwa [cofaceFree,residual_mul]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_gap
#print axioms A211384Rounding.Peak.orbit_center_free
