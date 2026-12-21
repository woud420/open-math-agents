import A211384Track22FiniteOrbitPrivateShape

/-!
# Charging the multiplier at the exact row with no chain loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_modulus (hq : IsPrime q) (hy : 1<y) (hd : y∣z)
    (hm : ∀ r∈y.primeFactors,cofaceFree q z (y/r)∣t) :
    cofaceFree q z y∣multiplier (q*y)*t := by
  have hp := Nat.zero_lt_of_lt hq.large
  have hv := Nat.mul_pos hp (Nat.zero_lt_of_lt hy)
  have h₀ : modulus (q*y)∣t*a z := by
    apply (part_spec _ _ _).mpr
    intro v hh hl he
    by_cases hx : q∣v
    · obtain ⟨u,rfl⟩ := hx
      obtain ⟨r,x,hr,hr',hu⟩ := prime_deletion (Nat.lt_of_mul_lt_mul_left hl)
        (Nat.dvd_of_mul_dvd_mul_left hp he)
      have h₁ : r∈y.primeFactors := Nat.mem_primeFactors.mpr
        ⟨prime_iff.mp hr,⟨x,hr'⟩,by omega⟩
      have h₂ := (residual_spec (positive (Nat.mul_pos hp (tie_mass_div h₁).1))).mp (hm r h₁)
      apply dvd_trans _ h₂
      apply divides
      apply Nat.mul_dvd_mul_left
      rwa [hr',Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hr.large)]
    exact Nat.dvd_mul_left_of_dvd (divides (dvd_trans
      ((hq.coprime_of_not_dvd hx).symm.dvd_of_dvd_mul_left he) hd)) _
  apply (residual_spec (positive hv)).mpr
  rw [←multiplier_eq hv,Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ h₀

theorem orbit_private_direct (hq : IsPrime q) (hy : 1<y) (hd : y∣z)
    (hm : ∀ r∈orbitPrivateShort q z y,cofaceFree q z (y/r)∣t) :
    cofaceFree q z y∣multiplier (q*y)*orbitPrivateRest q z y*t := by
  rw [Nat.mul_assoc]
  apply orbit_private_modulus hq hy hd
  intro r hr
  by_cases hl : r∈orbitPrivateShort q z y
  · exact Nat.dvd_mul_left_of_dvd (hm r hl) _
  exact Nat.dvd_mul_right_of_dvd (Finset.dvd_prod_of_mem
    (fun i=>cofaceFree q z (y/i)) (Finset.mem_sdiff.mpr ⟨hr,hl⟩)) _

end A211384Rounding
#print axioms A211384Rounding.orbit_private_modulus
#print axioms A211384Rounding.orbit_private_direct
