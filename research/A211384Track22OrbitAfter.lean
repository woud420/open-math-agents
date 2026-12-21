import A211384Track22OrbitStep
import A211384Track22Dyadic

/-!
# Starting repeated doubling just above a specified index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_after (h : Prior n) (hd : 1<d) (hu : 0<u) (hv : v<n)
    (he : 2^m*(u+3*d)≤v+d) :
    Q 2 d^m*a u≤a v := by
  obtain ⟨j,hj,ho,hl,ht⟩ := odd_above (by omega : 0<d) hu
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hl))
    (h.repeat_odd hd hj ho (Nat.le_trans
      (Nat.mul_le_mul_left _ (by rw [Nat.succ_mul];omega)) he) hv)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_after
