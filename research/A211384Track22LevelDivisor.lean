import A211384Track22LevelCarry

/-!
# All divisors of a greedy multiplier in terms of earlier quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem multiplier_dvd_iff (hz : 0<z) :
    d∣multiplier z ↔ d∣a z ∧ ∀ i, 0<i → i<z → i∣z → d*a i∣a z := by
  rw [←Nat.mul_dvd_mul_iff_right (modulus_pos z),multiplier_eq hz]
  constructor
  · intro hh
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right ..) hh,fun i hi hl hv=>Nat.dvd_trans
      (Nat.mul_dvd_mul_left _ ((part_spec z z _).mp (Nat.dvd_refl _) i hi hl hv)) hh⟩
  rintro ⟨he,hh⟩
  have hx : modulus z∣a z/d :=
    (part_spec ..).mpr fun i hi hl hv => (Nat.dvd_div_iff_mul_dvd he).mpr (hh i hi hl hv)
  have hy := Nat.mul_dvd_mul_left d hx
  rwa [Nat.mul_div_cancel' he] at hy

theorem multiplier_deletions (hz : 1<z) :
    d∣multiplier z ↔ ∀ r x, IsPrime r → z=r*x → d∣Q r x := by
  constructor
  · intro hh r x hr he
    have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
    apply Nat.dvd_of_mul_dvd_mul_right (positive hx)
    rw [quot,←he]
    apply Nat.dvd_trans (Nat.mul_dvd_mul hh (by rw [he];exact in_modulus hr.large hx :
      a x∣modulus z))
    rw [multiplier_eq (by omega : 0<z)]
    exact Nat.dvd_refl _
  intro hh
  obtain ⟨r,hr,x,he⟩ := prime_factor hz
  have ht := hh r x hr he
  apply (multiplier_dvd_iff (by omega)).mpr
  refine ⟨by rw [he,←quot];exact Nat.dvd_mul_right_of_dvd ht _,?_⟩
  intro i hi hl hv
  obtain ⟨s,y,hs,hf,hu⟩ := prime_deletion hl hv
  rw [hf,←quot]
  exact Nat.mul_dvd_mul (hh s y hs hf) (divides hu)

theorem divisor_quot (ha : k∣a z) :
    d∣a z/k ↔ d*k∣a z := by
  rw [Nat.dvd_div_iff_mul_dvd ha,Nat.mul_comm k]

end A211384Rounding
#print axioms A211384Rounding.multiplier_dvd_iff
#print axioms A211384Rounding.multiplier_deletions
#print axioms A211384Rounding.divisor_quot
