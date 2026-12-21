import A211384Track22FiniteOrbitBowFixed
import A211384Track22OrbitDirectCommon

/-!
# A stronger direct sufficient test and a precise necessary condition for its failure
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_descent (hd : d ∣ n) (hi : j+1 ∣ n-1)
    (hn : 1 < n) (hj : 25 ≤ j) (hs : a n=a (n-1)+1) (hc : ¬Nat.Prime (j+1))
    (hk : 0 < k) (hv : c ≤ k) (he : a d=k*a j+c)
    (hr : a (j+1) ∣ (k-c)*Q (n/d) d+1)
    (hm : Nat.gcd (a (j+1)) k*modulus (j+1) ≤ a (j+1)) :
    Earlier n := by
  have h₁ := (orbit_direct_step hd hi hn (by omega) hs hk hv he hm).mp hr
  have h₂ := Nat.le_of_dvd (by omega : 0 < n-1) hi
  exact ⟨j+1,by omega,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq,Nat.add_sub_cancel,h₁]⟩

theorem orbit_direct_square_descent (hp : IsPrime p) (hj : 25 ≤ j) (he : p=2*j+1)
    (hs : a (p*p)=a (p*p-1)+1) (hc : ¬Nat.Prime (j+1))
    (hv : a (j+1) ∣ (Q 2 j-1)*Q p p+1)
    (ht : Nat.gcd (a (j+1)) (Q 2 j)*modulus (j+1) ≤ a (j+1) ∨
      ¬Nat.gcd (a (j+1)) (a j) ∣ Q 2 j ∨
      (Q 2 j-1)*modulus (j+1) < a j+Q 2 j) :
    Earlier (p*p) := by
  have h₁ := lt_index hp.large (by omega : 0 < p)
  rcases orbit_direct_square hp (by omega) he hs hv with h|⟨h,h₀,h₂,_⟩
  · exact ⟨j+1,by omega,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq,Nat.add_sub_cancel,h]⟩
  have h₃ := Nat.gcd_pos_of_pos_left (Q 2 j) (positive (by omega : 0 < j+1))
  have h₄ := modulus_pos (j+1)
  have h₅ := Nat.mul_lt_mul_of_pos_left (by omega : modulus (j+1)-1 < modulus (j+1)) h₃
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_descent
#print axioms A211384Rounding.orbit_direct_square_descent
