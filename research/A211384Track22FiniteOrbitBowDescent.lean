import A211384Track22FiniteOrbitBow
import A211384Track22OrbitBowUniversal

/-!
# Descent to any composite successor of a proper divisor of the prime predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_descent (hp : IsPrime p) (hl : 3 ≤ p) (hd : p ∣ n)
    (hy : p-1 ∣ n-1) (hn : p < n) (hs : a n=a (n-1)+1)
    (he : i ∣ n-1) (hj : 25 ≤ j) (hf : s*j=p-1) (hk : 2 ≤ s)
    (hc : ¬Nat.Prime (j+1))
    (hb : b ∣ residual (a i) (a (p-1))) (hg : b ∣ a (j+1))
    (hu : 0 < u) (hw : u < b) (hm : u*orbitBowScale p n%b=v)
    (ht : v*(Q s j*modulus (j+1)-1) < b+u)
    (hv : u < v*(2*Q s j-1)) :
    Earlier n := by
  have h₁ := (orbit_bow_universal hp hl hd hy hn hs he (by omega) hf hk hb hg hu hw hm ht hv).1
  have h₂ := Nat.le_mul_of_pos_left j (by omega : 0 < s)
  exact ⟨j+1,by omega,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq,Nat.add_sub_cancel,h₁]⟩

theorem orbit_bow_square_descent (hp : IsPrime p) (hj : 25 ≤ j) (he : p=2*j+1)
    (hs : a (p*p)=a (p*p-1)+1) (hc : ¬Nat.Prime (j+1))
    (hb : b ∣ residual (a (p*p-1)) (a (p-1))) (hg : b ∣ a (j+1))
    (hu : 0 < u) (hw : u < b) (hm : u*orbitBowScale p (p*p)%b=v)
    (ht : v*(Q 2 j*modulus (j+1)-1) < b+u)
    (hv : u < v*(2*Q 2 j-1)) :
    Earlier (p*p) := by
  have hh := orbit_bow_id (by omega : 1 ≤ p)
  exact orbit_bow_descent hp (by omega) (Nat.dvd_mul_right ..)
    (by rw [show p*p-1=(p-1)*(p+1) by omega];exact Nat.dvd_mul_right ..)
    (lt_index hp.large (by omega)) hs (Nat.dvd_refl _) hj (by omega) (by decide)
    hc hb hg hu hw hm ht hv

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_descent
#print axioms A211384Rounding.orbit_bow_square_descent
