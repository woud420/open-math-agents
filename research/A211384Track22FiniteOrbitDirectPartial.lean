import A211384Track22FiniteOrbitDirect
import A211384Track22OrbitDirectPartial

/-!
# Partial residue descent at any divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_partial_descent (hd : d ∣ n) (hi : j+1 ∣ n-1)
    (hn : 1 < n) (hj : 25 ≤ j) (hs : a n=a (n-1)+1) (hc' : ¬Nat.Prime (j+1))
    (hk : 0 < k) (hc : c ≤ k) (he : a d=k*a j+c)
    (hm : Nat.gcd (a (j+1)) k * (modulus (j+1)-1) <
      Nat.gcd (a (j+1)) ((k-c)*Q (n/d) d+1)) :
    Earlier n := by
  have h := orbit_direct_partial hd hi hn (by omega) hs hk hc he hm
  have := Nat.le_of_dvd (by omega : 0 < n-1) hi
  exact ⟨j+1,by omega,by omega,hc',by omega,by omega,by rw [←a_eq,←a_eq,Nat.add_sub_cancel,h]⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_partial_descent
