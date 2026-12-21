import A211384Track22FiniteOrbitDivide
import A211384Track22OrbitLowerPrime

/-!
# Repeat each quotient below the same cutoff and keep the cost of the common term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_share_cost (h : Prior n) (hp : IsPrime r) (hw : w<n)
    (he : r*x≤3*w) (hs : s∈x.primeFactors) (hi : 1<x/s)
    (hv : 3*rungStretch r t≤r*s) :
    Q r (x/s)^t*a (x/s)≤a w := by
  have hd := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hs).2.1
  have hz := orbit_delete_depth he hd.symm hv
  have hc := h.rung_stretch_cost hp hi (lt_of_le_of_lt hz hw)
  apply Nat.le_trans (Nat.mul_le_mul_right _ hc)
  rw [quot]
  exact term_mono hz

theorem orbit_share_basic (he : r*x≤3*w) (hs : s∈x.primeFactors) (hv : 3≤s) :
    Q r (x/s)*a (x/s)≤a w := by
  rw [quot]
  exact term_mono (orbit_delete_range he
    (Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hs).2.1).symm hv)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_share_cost
#print axioms A211384Rounding.orbit_share_basic
