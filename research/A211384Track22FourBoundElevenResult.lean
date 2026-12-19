import A211384Track22FourBoundElevenLast

/-!
# Uniform exclusion for four odd primes when eleven divides their product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.four_eleven (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r s, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      3≤p → 3≤q → 3≤r → 3≤s → w≤p*(q*(r*s)) → 2*(p*(q*(r*s)))<n →
      11∣p*(q*(r*s)) → Q 2 (p*(q*(r*s)))≤b → c*modulus (p*(q*(r*s)))<a (p*(q*(r*s))) := by
  obtain ⟨u,l,hu⟩ := hg.four_odd b c
  obtain ⟨v,hv⟩ := hg.fb_eleven_last b c
  obtain ⟨w,hw⟩ := hg.four_seven b c
  refine ⟨w+u+11*(v*(v*v))+1,?_⟩
  intro n p q r s h hp hq hr hs hi hj hk hl ht hn hd hc
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨i,j,k,m,h₁,h₂,h₃,h₄,h₅,_,h₆,h₇,h₈,he⟩ := hu n p q r s h hp hq hr hs hi hj hk hl
    (by omega) hn hc hm
  rw [he] at ht hn hd hc hm
  have hi₁ := odd_prime_not_even h₁ (by omega)
  have hi₂ : i≠9 := by
    intro he
    rcases h₁.factors 3 (by rw [he];decide) with e|e <;> omega
  have hi₃ : i≠7 := by
    intro hi₃
    subst i
    exact Nat.not_le_of_lt (hw n _ _ _ _ h h₁ h₂ h₃ h₄ (by omega) (by omega) (by omega)
      (by omega) (by omega) hn (Nat.dvd_mul_right ..) hc) hm
  have hi' : i=11 := by
    by_cases hv : 11∣i
    · exact ((h₁.factors 11 hv).resolve_left (by decide)).symm
    have := fix_three_dvd h₂ h₃ h₄ elevenPrime
      ((elevenPrime.coprime_of_not_dvd hv).dvd_of_dvd_mul_left hd)
    omega
  subst i
  have := hv n j k m h h₂ h₃ h₄ h₆ h₇ h₈ hn hc hm
  have := Nat.mul_le_mul (by omega : j≤v) (Nat.mul_le_mul (by omega : k≤v)
    (by omega : m≤v))
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.four_eleven
