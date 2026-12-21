import A211384Track22FiniteJointLossOrbitSeven

/-!
# Keeping the greatest common divisor of two deletion terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_hept_save (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (hne : r≠s)
    (hx : r*s∣z) (hm : a z=modulus z) :
    a z*a (z/(r*s))≤∏ i∈z.primeFactors,a (z/i) := by
  let f := fun i=>a (z/i)
  let e := z.primeFactors.erase r
  have hs' : s∈e := Finset.mem_erase.mpr ⟨hne.symm,hs⟩
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hs
  have hv : 0<z/(r*s) := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hx)
    (Nat.mul_pos hp.pos hp'.pos)
  have h₁ : a (z/(r*s))∣Nat.gcd (f r) (f s) := by
    apply Nat.dvd_gcd
    · apply divides
      rw [←Nat.div_div_eq_div_mul]
      exact Nat.div_dvd_of_dvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp
        (by rw [Nat.mul_div_cancel' hd];exact hx))
    apply divides
    rw [Nat.mul_comm r s,←Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd ((Nat.mul_dvd_mul_iff_left hp'.pos).mp
      (by rw [Nat.mul_div_cancel' hd',Nat.mul_comm s r];exact hx))
  have h₂ : modulus z∣(∏ i∈e.erase s, f i)*Nat.lcm (f r) (f s) := by
    by_contra hu
    obtain ⟨k,i,hk,he,hv⟩ := missing_modulus hu
    have hk' : k∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hk,⟨i,he⟩,hz⟩
    have he' : z/k=i := by rw [he,Nat.mul_div_cancel_left _ (by have := hk.large;omega)]
    rw [←he'] at hv
    apply hv
    by_cases hk₀ : k=r
    · subst k;exact Nat.dvd_mul_left_of_dvd (Nat.dvd_lcm_left ..) _
    by_cases hk₀' : k=s
    · subst k;exact Nat.dvd_mul_left_of_dvd (Nat.dvd_lcm_right ..) _
    exact Nat.dvd_mul_right_of_dvd (Finset.dvd_prod_of_mem f
      (Finset.mem_erase.mpr ⟨hk₀',Finset.mem_erase.mpr ⟨hk₀,hk'⟩⟩)) _
  apply Nat.le_of_dvd (Finset.prod_pos fun _ hi=>positive (joint_hept_pos hi))
  change _∣∏ i∈z.primeFactors,f i
  rw [hm,←Finset.prod_erase_mul _ f hr]
  change _∣(∏ i∈e,f i)*f r
  rw [←Finset.prod_erase_mul e f hs',Nat.mul_assoc,Nat.mul_comm (f s),←Nat.gcd_mul_lcm (f r) (f s)]
  exact dvd_trans (Nat.mul_dvd_mul h₂ h₁) (dvd_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.joint_hept_save
