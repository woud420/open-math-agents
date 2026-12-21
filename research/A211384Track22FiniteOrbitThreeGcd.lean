import A211384Track22FiniteOrbitCenterBlocked
import A211384Track22OrbitThreeDivide
import A211384Track22FiniteGreedyOriginWideTriangleMeet

/-!
# Restoring the common gcd in the estimate for three terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_three_gcd (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    Nat.gcd (Nat.lcm x y) z∣Nat.lcm (Nat.gcd x z) (Nat.gcd y z) := by
  have hx' := Nat.gcd_pos_of_pos_left z hx
  have hy' := Nat.gcd_pos_of_pos_left z hy
  have hu := Nat.lcm_pos hx hy
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hu).ne'
    (Nat.lcm_pos hx' hy').ne').mp
  intro t
  rw [Nat.factorization_gcd hu.ne' hz.ne',Nat.factorization_lcm hx'.ne' hy'.ne',
    Nat.factorization_lcm hx.ne' hy.ne',Nat.factorization_gcd hx.ne' hz.ne',
    Nat.factorization_gcd hy.ne' hz.ne',Finsupp.inf_apply,Finsupp.sup_apply,
    Finsupp.sup_apply,Finsupp.inf_apply,Finsupp.inf_apply]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_three_gcd
