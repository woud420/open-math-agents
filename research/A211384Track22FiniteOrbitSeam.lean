import A211384Track22FiniteOrbitJunctionEnd
import A211384Track22OrbitSeamTest

/-!
# Descent to a composite divisor of the predecessor at an unrestricted index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seam_descent (hd : d ∣ n) (hq : q ∣ n-1) (hn : 1<n)
    (hs : a n = a (n-1)+1) (hc : ¬Nat.Prime q) (hl : 26 ≤ q) (hx : x ≤ d)
    (hf : Q (n/d) d*(a d-a x) ≤ 2*Q ((n-1)/q) q)
    (hg : Q ((n-1)/q) q*modulus q+1 < Q (n/d) d*(a d-a x)+
      Nat.gcd (Q (n/d) d*a x) (Q ((n-1)/q) q*a (q-1))) :
    Earlier n := by
  have hh : Q (n/d) d*a d=Q ((n-1)/q) q*a q+1 := by
    rw [quot,quot,Nat.div_mul_cancel hd,Nat.div_mul_cancel hq,hs]
  have hu := orbit_seam_unit hx (by omega) hh (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hf hg
  have hi := Nat.le_of_dvd (by omega : 0<n-1) hq
  exact ⟨q,by omega,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq,hu]⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_seam_descent
