import A211384Track22FiniteOrbitLocalFactor
import A211384Track22OrbitAfter
import A211384Track22FiniteCofaceTrimFuel

/-!
# Bounding the quotient left after deleting the entire exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_after (h : Peak p q z) (hi : 2≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hz : w<z) (hw : 8*i*(z-w)≤w)
    (hx : x∣z) (hy : 2^m*(q*x+3*(i*w))≤q*z+i*w) :
    a z^(i*m)*Nat.gcd (a (q*x)) (a z)≤a w^(i*m)*faceTrim q z x*a z := by
  have h₀ := Nat.le_mul_of_pos_right (8*i) (by omega : 0<z-w)
  have he := Nat.le_mul_of_pos_left w (by omega : 0< i)
  have hp' := h.pair.left.large
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hz' : 0<z := by omega
  have hx' := Nat.pos_of_dvd_of_pos hx hz'
  have hn : q*z<p*q*z := by
    rw [Nat.mul_assoc]
    exact lt_index hp' (Nat.mul_pos hq' hz')
  have ha := h.before.orbit_after (by omega : 1< i*w) (Nat.mul_pos hq' hx') hn hy
  have hb := Nat.pow_le_pow_left (h.orbit_local_double (by omega) hp hq hz hw) m
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hb
  apply Nat.le_of_mul_le_mul_right _ (coface_free_pos (z:=z) hq' hx')
  rw [Nat.mul_right_comm (a w^_*_),Nat.mul_assoc (a w^_),
    face_trim_mul hq' hz' hx, Nat.mul_assoc (a w^_),quot,
    Nat.mul_assoc,Nat.mul_comm (Nat.gcd ..),cofaceFree,residual_mul]
  exact le_trans (Nat.mul_le_mul_right _ hb) (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ha)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_after
