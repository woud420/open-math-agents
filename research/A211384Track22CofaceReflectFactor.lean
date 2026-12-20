import A211384Track22CofaceReflectPower
import A211384Track22CofaceException

/-!
# The exposed factor at the binary deletion and a fifth power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_factor (h : Peak p q (2*x)) (hx : 1<x)
    (hp : p≠2) (hk : 2^(k+1)*(p+1)≤p*q+1) :
    Q 2 x^k<cofaceFree q (2*x) x := by
  have hh := h.binary_reflect_power hx hp hk
  rw [coface_free_eq (Nat.zero_lt_of_lt h.pair.right.large) (by omega : 0<x)]
  rw [Nat.pow_succ,←residual_mul (Q q x) (Q 2 x)] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=Q 2 x)
  exact Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (q_pos (by decide) (by omega)) (Nat.gcd_dvd_right ..)))

theorem Peak.reflect_five (h : Peak p q (2*x)) (hx : 1<x)
    (hp : p≠2) (hq : 5≤q) (hc : a (2*x-1)^3<36*a (2*x)) :
    a (2*x-1)^5<1296*a (q*x) := by
  have hh := Nat.pow_lt_pow_left hc (by decide : 2≠0)
  rw [←Nat.pow_mul,Nat.mul_pow] at hh
  have ht := Nat.lt_trans hh (Nat.mul_lt_mul_of_pos_left (h.binary_reflect hx hp hq)
    (by decide : 0<36^2))
  rw [show 3*2=5+1 by decide,Nat.pow_succ,←Nat.mul_assoc] at ht
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ht
    (Nat.mul_le_mul_left _ (term_mono (by omega : x≤2*x-1))))

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_factor
#print axioms A211384Rounding.Peak.reflect_five
