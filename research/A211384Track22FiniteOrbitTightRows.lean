import A211384Track22FiniteOrbitPrefixWitness
import A211384Track22OrbitTightSpill
import A211384Track22FiniteCornerNumExact

/-!
# A switch in a short interval requires more than one prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_tight_modulus (hi : 0 < i) :
    modulus i = (primeRows i).lcm a := by
  apply Nat.dvd_antisymm
  · apply (part_spec ..).mpr
    intro d hd hs hu
    obtain ⟨w,hw,hv⟩ := prime_cut_above (z := i) (i := d) ⟨hd,hs,hu⟩
    exact Nat.dvd_trans (divides hv) (Finset.dvd_lcm ((prime_rows_iff hi).mpr hw))
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨hh,hs,hu⟩,_⟩ := (prime_rows_iff hi).mp hd
  exact (part_spec i i (modulus i)).mp (Nat.dvd_refl _) d hh hs hu

theorem orbit_tight_row (hi : 0 < i) (hd : d ∈ primeRows i) (hu : i ≤ 2*q) :
    0 < d ∧ d ≤ q ∧ a d ≤ a q := by
  obtain ⟨⟨hh,hs,he⟩,hf⟩ := (prime_rows_iff hi).mp hd
  have ht := Nat.mul_le_mul_right d (show 2 ≤ i/d from hf.large)
  rw [Nat.div_mul_cancel he] at ht
  exact ⟨hh, by omega, term_mono (by omega)⟩

theorem orbit_tight_many (hi : 0 < i) (hu : i ≤ 2*q) (ht : a q < modulus i) :
    ∃ d e, d ∈ primeRows i ∧ e ∈ primeRows i ∧ d ≠ e := by
  rw [orbit_tight_modulus hi] at ht
  by_cases he : (primeRows i).Nonempty
  · obtain ⟨d,hd⟩ := he
    by_contra! h
    have hs : (primeRows i).lcm a ∣ a d := by
      apply Finset.lcm_dvd
      intro e hh
      rw [h e d hh hd]
    have hv := orbit_tight_row hi hd hu
    have := Nat.le_of_dvd (positive hv.1) hs
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.lcm_empty] at ht
  have := positive (by omega : 0 < q)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_tight_modulus
#print axioms A211384Rounding.orbit_tight_many
