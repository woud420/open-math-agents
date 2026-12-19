import A211384Track22FourOddBuild

/-!
# The smallest of four distinct odd primes is uniformly bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

set_option exponentiation.threshold 3000

theorem AboveTwo.four_odd_least (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r s, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      p<q → q<r → r<s → 2*(p*(q*(r*s)))<n → Q 2 (p*(q*(r*s)))≤b →
      a (p*(q*(r*s)))≤c*modulus (p*(q*(r*s))) → p<w := by
  obtain ⟨u,hu⟩ := hg.fo_rules (b+c)
  obtain ⟨v,hv⟩ := hg.triples.high ((b+c)^2500)
  refine ⟨max (u+v+10) (2^608028),?_⟩
  intro n p q r s h hp hq hr hs hi hj hk hn hc hm
  apply Nat.lt_of_not_ge
  intro hh
  obtain ⟨ht,hl⟩ := Nat.max_le.mp hh
  have h₁ := Nat.le_mul_of_pos_right q (Nat.mul_pos (by omega : 0<r) (by omega : 0<s))
  have h₂ := Nat.le_mul_of_pos_left (q*(r*s)) (by omega : 0<p)
  have h₃ : ¬2∣p*(q*(r*s)) := by
    intro he
    have hv := (twoPrime.coprime_of_not_dvd (odd_prime_not_even hp (by omega))).dvd_of_dvd_mul_left he
    have hx := fix_three_dvd hq hr hs twoPrime hv
    omega
  have h₄ : OddBand n (b+c) (p*(q*(r*s))) := ⟨h,⟨by omega,hn,by omega⟩,h₃⟩
  have h₅ := hu n _ h₄
  have hp' : Factor (p*(q*(r*s))) p := ⟨hp,Nat.dvd_mul_right ..⟩
  have hq' : Factor (p*(q*(r*s))) q := ⟨hq,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _⟩
  have hr' : Factor (p*(q*(r*s))) r := ⟨hr,Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _) _⟩
  have hs' : Factor (p*(q*(r*s))) s := ⟨hs,Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _) _⟩
  obtain ⟨d,hd⟩ := high_exists (by omega : 1<q*(r*s))
  have h₆ := h₅.centers hp' hq' hr' hs' (by omega) hi hj hk
  exact Nat.not_le_of_lt (hv _ _ (by omega) hd) (h₆.maximum h hd hp hq hr hs hi hj hk hl hn
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.four_odd_least
