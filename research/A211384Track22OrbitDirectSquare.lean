import A211384Track22OrbitDirectCross

/-!
# A direct test at a prime square with no comparison of the surrounding quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_square (hp : IsPrime p) (hj : 2 ≤ j) (he : p=2*j+1)
    (hs : a (p*p)=a (p*p-1)+1)
    (hv : a (j+1) ∣ (Q 2 j-1)*Q p p+1) :
    a (j+1)=a j+1 ∨
    (a (j+1) ≤ Nat.gcd (a (j+1)) (Q 2 j)*(modulus (j+1)-1) ∧
      Nat.gcd (a (j+1)) (a j) ∣ Q 2 j ∧
      a j+Q 2 j ≤ (Q 2 j-1)*modulus (j+1) ∧
      ∃ w, 0 < w ∧ w < Q 2 j ∧ w*a (j+1)=Q 2 j*(a j+1)) := by
  by_cases ha : a (j+1)=a j+1
  · exact .inl ha
  have h₀ := orbit_bow_id (by omega : 1 ≤ p)
  have h₁ := lt_index hp.large (by omega : 0 < p)
  have h₂ : j+1 ∣ p*p-1 := by
    rw [show p*p-1=(p-1)*(p+1) by omega]
    exact Nat.dvd_mul_left_of_dvd ⟨2,by rw [Nat.mul_comm];omega⟩ _
  have h₃ := orbit_junction_two (by omega : 0 < j)
  have h₄ : a p=Q 2 j*a j+1 := by rw [quot,prime_step hp (by omega),he,Nat.add_sub_cancel]
  have h₅ : a (j+1) ∣ (Q 2 j-1)*Q (p*p/p) p+1 := by
    rw [Nat.mul_div_cancel_left _ (by omega)];exact hv
  have h₆ := orbit_direct_obstruction (Nat.dvd_mul_right p p) h₂ (by omega)
    hj hs (by omega) (by omega) h₄ h₅ ha
  have h₇ := (orbit_direct_prime hp (by omega) (Nat.dvd_mul_right p p)
    h₂ (by omega) (by omega) hs (by omega : 2*j=p-1)).mp h₅
  obtain ⟨w,hw,hl,ht,hj',hm⟩ := orbit_direct_ratio (increases j) (by omega) h₇
  have hi : w < Q 2 j := Nat.lt_of_le_of_ne hl (fun h => ha (hj'.mp h))
  have hg := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at hg
  exact .inr ⟨h₆.1,h₆.2,Nat.le_trans (hm hi) (Nat.mul_le_mul_left _ (by omega)),w,hw,hi,ht⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_square
