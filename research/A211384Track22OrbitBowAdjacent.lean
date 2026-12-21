import A211384Track22OrbitBowWeighted

/-!
# Both neighbors test the same reduced quotient difference
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_adjacent (hd : 3 ≤ d) {H m : Nat}
    (he : H*a d=m*(a (d+1)-a d)+1)
    (hb : H*modulus d ≤ Nat.gcd (a (d-1)) (m*(a (d+1)-a d))) :
    H=1 ∧ a d=a (d-1)+1 :=
  orbit_bow_weighted hd he (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hb

theorem orbit_bow_right (hd : 2 ≤ d) {H m : Nat}
    (he : H*a d=m*(a (d+1)-a d)+1)
    (hb : H*modulus (d+1) ≤ Nat.gcd (a d) (m+H)) :
    H=1 ∧ a (d+1)=a d+1 := by
  have h₁ := increases d
  have h₂ : H*a (d+1)=(m+H)*(a (d+1)-a d)+1 := by
    have ht := Nat.mul_le_mul_left H (Nat.le_of_lt h₁)
    rw [Nat.add_mul,Nat.mul_sub H]
    omega
  have hf := orbit_bow_weighted (by omega : 3 ≤ d+1) h₂
    (by rw [Nat.add_sub_cancel];exact Nat.gcd_dvd_left .. : Nat.gcd (a d) (m+H) ∣ a (d+1-1))
    (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right ..) _) hb
  rwa [Nat.add_sub_cancel] at hf

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_adjacent
#print axioms A211384Rounding.orbit_bow_right
