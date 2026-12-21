import A211384Track22FiniteOrbitLocalRepeat

/-!
# Exceptional factors inherit the cumulative jump without either rounding assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_factor (h : Peak p q z) (hi : 2≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hz : w<z) (hw : 8*i*(z-w)≤w)
    (he : z=r*x) (hr : 0<r)
    (hy : 2^m*(2*(i*w))≤q*x+i*w) :
    a z^(i*m+(i-2))≤a w^(i*m+(i-2))*cofaceFree q z x := by
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  have hx : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have h₁ : q*x<p*q*z := by
    rw [Nat.mul_assoc p]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show x≤z by
      rw [he];exact Nat.le_mul_of_pos_left _ hr))
      (lt_index hp' (Nat.mul_pos (by omega) (by omega)))
  have ha := h.orbit_local_repeat hi hp hq hz hw hy h₁
  have hb := Nat.le_of_dvd (positive (by omega : 0<z))
    (Nat.gcd_dvd_right (a (q*x)) (a z))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.mul_assoc (a w^_)]
  apply le_trans ha
  apply Nat.mul_le_mul_left
  rw [cofaceFree]
  exact le_trans (Nat.le_of_eq (residual_mul ..).symm) (Nat.mul_le_mul_left _ hb)

theorem Peak.orbit_local_quotient (h : Peak p q z) (hi : 2≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hz : w<z) (hw : 8*i*(z-w)≤w)
    (hy : 2^m*(2*(i*w))≤q*z+i*w) :
    a z^(i*m+(i-2))≤a w^(i*m+(i-2))*Q q z := by
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  have hn : q*z<p*q*z := by
    rw [Nat.mul_assoc p]
    exact lt_index hp' (Nat.mul_pos (by omega) (by omega))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.mul_assoc (a w^_),quot]
  exact h.orbit_local_repeat hi hp hq hz hw hy hn

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_factor
#print axioms A211384Rounding.Peak.orbit_local_quotient
