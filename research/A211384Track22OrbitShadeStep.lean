import A211384Track22OrbitPrivateOverlap
import A211384Track22TriShift

/-!
# Repeating a surviving quotient inside a larger interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_shade_divides (hq : 0<q) (hx : 0<x) (hd : x∣z) :
    cofaceFree q z x∣Q q x := by
  apply (residual_spec (positive (Nat.mul_pos hq hx))).mpr
  rw [←quot q x]
  exact Nat.mul_dvd_mul_left _ (divides hd)

theorem Prior.orbit_shade_step (h : Prior n) (hq : 0<q) (ho : ¬2∣q)
    (hx : 1<x) (hd : x∣z) (hn : q^k*x<n) :
    cofaceFree q z x^k≤Q (q^k) x := by
  have he := h.tri_repeat hq ho hx (by decide : 0<1)
    (show q^k*(1*x)<n by rw [Nat.one_mul];exact hn)
  rw [Nat.one_mul,←quot] at he
  have hp := Nat.zero_lt_of_lt hx
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd (q_pos hq hp)
    (orbit_shade_divides hq hp hd)) _) (Nat.le_of_mul_le_mul_right he (positive hp))

end A211384Rounding
#print axioms A211384Rounding.orbit_shade_divides
#print axioms A211384Rounding.Prior.orbit_shade_step
