import A211384Track22FiniteOrbitBowDescent
import A211384Track22OrbitBowFixed

/-!
# One specific trial for a composite successor including the half-index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_fixed_descent (hp : IsPrime p) (hl : 3 ≤ p) (hd : p ∣ n)
    (hy : p-1 ∣ n-1) (hn : p < n) (hs : a n=a (n-1)+1)
    (hj : 25 ≤ j) (hf : s*j=p-1) (hk : 2 ≤ s) (hi : j+1 ∣ n-1)
    (hc : ¬Nat.Prime (j+1))
    (ht : Q s j*(Q s j*modulus (j+1))*modulus (j+1) < a (j+1))
    (hv : (Q s j-1)*orbitBowScale p n%orbitBowBase s j=1) :
    Earlier n := by
  have h₁ := (orbit_bow_fixed hp hl hd hy hn hs (by omega) hf hk hi ht).mp hv
  have h₂ := Nat.le_mul_of_pos_left j (by omega : 0 < s)
  exact ⟨j+1,by omega,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq,Nat.add_sub_cancel,h₁]⟩

theorem orbit_bow_fixed_square (hp : IsPrime p) (hj : 25 ≤ j) (he : p=2*j+1)
    (hs : a (p*p)=a (p*p-1)+1) (hc : ¬Nat.Prime (j+1))
    (ht : Q 2 j*(Q 2 j*modulus (j+1))*modulus (j+1) < a (j+1))
    (hv : (Q 2 j-1)*orbitBowScale p (p*p)%orbitBowBase 2 j=1) :
    Earlier (p*p) := by
  have hh := orbit_bow_id (by omega : 1 ≤ p)
  have h₀ : p*p-1=(p-1)*(p+1) := by omega
  exact orbit_bow_fixed_descent hp (by omega) (Nat.dvd_mul_right ..)
    (by rw [h₀];exact Nat.dvd_mul_right ..) (lt_index hp.large (by omega)) hs
    hj (by omega) (by decide) (by rw [h₀];exact Nat.dvd_mul_left_of_dvd ⟨2,by rw [Nat.mul_comm];omega⟩ _)
    hc ht hv

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_fixed_descent
#print axioms A211384Rounding.orbit_bow_fixed_square
