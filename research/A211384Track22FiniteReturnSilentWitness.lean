import A211384Track22FiniteReturnSilentEarly

/-!
# The lost bit must enter through a definitely odd deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_odd_source (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) :
    ∃ r, r∈z.primeFactors ∧ r≠2 ∧ ¬2∣Q r (2*(z/r)) := by
  have hl := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.1
  have hd : 2∣Q 2 z := ⟨_,hl⟩
  obtain ⟨x,u,hu⟩ := side_source twoPrime (by omega : 0<z)
    (h.step_resets (by omega) hb hs hf).2.1 twoPrime hd
  obtain ⟨r,hr,ht⟩ := prime_factor hu.larger
  have hv : r∣z := Nat.dvd_trans ht (by rw [hu.base];exact Nat.dvd_mul_right ..)
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,hv,by omega⟩,
    fun he=>hu.missing (he ▸ ht), Nat.prime_two.coprime_iff_not_dvd.mp
      (hu.clean_prime (by decide) ht (by have := hr.large;omega) (Nat.mul_div_cancel' hv).symm)⟩

theorem return_silent_seed (hr : r∈z.primeFactors) (hne : r≠2) (ho : 2∣z)
    (hh : 3∣z ∧ r<181 ∨ ¬5∣z ∧ r<53 ∨ r<167 ∧ r≠5 ∧ r≠53 ∧ r≠61 ∧ r≠103) :
    ∃ x, 2≤x ∧ x≤6 ∧ x∣2*(z/r) ∧ 2∣Q r x := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have h₁ := Nat.lt_of_le_of_ne hp.two_le (Ne.symm hne)
  have hx : 2∣z/r := by
    have ht := (Nat.coprime_primes hp Nat.prime_two).mpr hne
    apply ht.symm.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' hd]
    exact ho
  by_cases h₂ : 2∣Q r 2
  · exact ⟨2,by decide,by decide,Nat.dvd_mul_right ..,h₂⟩
  by_cases h₄ : 2∣Q r 4
  · exact ⟨4,by decide,by decide,Nat.mul_dvd_mul_left 2 hx,h₄⟩
  obtain ⟨ha,hb,_⟩ := return_silent_primes hp h₁ h₂ h₄
  have hs : 3∣z ∧ r<181 := by
    rcases hh with h|⟨hh,hl⟩|h
    · exact h
    · rw [show r=5 by omega] at hd;contradiction
    omega
  have ht : 3∣z/r := by
    have hg := (Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)
    apply hg.symm.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' hd]
    exact hs.1
  rcases hb hs.2 with h|h
  · exact ⟨3,by decide,by decide,Nat.dvd_mul_left_of_dvd ht _,h⟩
  exact ⟨6,by decide,by decide,Nat.mul_dvd_mul_left 2 ht,h⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.return_odd_source
#print axioms A211384Rounding.return_silent_seed
