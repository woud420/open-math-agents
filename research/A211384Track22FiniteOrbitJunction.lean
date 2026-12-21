import A211384Track22FiniteOrbitLayerChain
import A211384Track22OrbitJunctionPin
import A211384Track22FiniteChoice

/-!
# Direct descent at a double immediately after three times a prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_descent (hj : 9 ≤ j) (hq : IsPrime q)
    (he : q = 2*j+1) (hl : d = 3*j+2) (hs : a (2*d) = a (2*d-1)+1)
    (hu : Q 2 (3*j) ≤ Q 2 d) (hv : Q 3 q ≤ Q 3 (q-1))
    (hm : 3*a (3*j) < 14*a (q-1)) (hc : ¬Nat.Prime d) : Earlier (2*d) := by
  obtain ⟨_,ha|ha⟩ := orbit_junction_low hq (by omega) he hl hs hu hv hm
  · have hh := (orbit_junction_odd hl hs).2.2.1
    have hp : ¬Nat.Prime (d-1) := fun hp => (odd_prime_not_even (prime_iff.mpr hp) (by omega)) (by omega)
    exact ⟨d-1,by omega,by omega,hp,by omega,by omega,by rw [←a_eq,←a_eq,show d-1-1=d-2 by omega]; exact ha⟩
  exact ⟨d,by omega,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq]; exact ha⟩

theorem orbit_junction_exception (hj : 9 ≤ j) (hq : IsPrime q)
    (he : q = 2*j+1) (hl : d = 3*j+2) (hs : a (2*d) = a (2*d-1)+1)
    (hu : Q 2 (3*j) ≤ Q 2 d) (hv : Q 3 q ≤ Q 3 (q-1))
    (hm : 3*a (3*j) < 14*a (q-1)) (hn : ¬Earlier (2*d)) : IsPrime d := by
  exact prime_iff.mpr (of_not_not fun hc => hn (orbit_junction_descent hj hq he hl hs hu hv hm hc))

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_descent
#print axioms A211384Rounding.orbit_junction_exception
