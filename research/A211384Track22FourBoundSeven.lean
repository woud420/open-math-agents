import A211384Track22FourBoundSpace

/-!
# The second prime in the squarefree four-prime case with least factor seven is bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_seven (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      7<q → q<r → r<s → 2*(7*(q*(r*s)))<n →
      Q 2 (7*(q*(r*s)))≤b → a (7*(q*(r*s)))≤c*modulus (7*(q*(r*s))) → q<w := by
  obtain ⟨u,hu⟩ := hg.fb_space (b+c)
  obtain ⟨v,hv⟩ := hg.fb_cases (b+c)
  obtain ⟨t,ht⟩ := hg.triples.isolated (b+c)
  refine ⟨u+v+t+1000,?_⟩
  intro n q r s h hq hr hs hh hi hj hn hc hm
  apply Nat.lt_of_not_ge
  intro hw
  have hk := h.fo_grid sevenPrime hq hr hs (by decide) hh hi hj hn
    (by omega : Q 2 (7*(q*(r*s)))≤b+c)
  have h₁ := Nat.le_mul_of_pos_right q (by omega : 0<r)
  have h₂ := Nat.mul_le_mul_left q (by omega : r+1≤s)
  rw [Nat.mul_add,Nat.mul_one] at h₂
  have h₃ := Nat.mul_le_mul_right s (by omega : q+1≤r)
  rw [Nat.add_mul,Nat.one_mul] at h₃
  have h₄ := Nat.mul_le_mul_right (r*s) (by omega : 1000≤q)
  have h₅ : 2*(q*r)<q*s := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) hk.five hk.six
  have h₆ : 2*(q*s)<r*s := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) hk.six hk.seven
  rw [Nat.mul_left_comm 2 q] at h₅
  rw [←Nat.mul_assoc] at h₆
  have h₇ := Nat.mul_le_mul_left q (Nat.lt_of_mul_lt_mul_left h₅ : 2*r+1≤s)
  have h₈ := Nat.mul_le_mul_right s (Nat.lt_of_mul_lt_mul_right h₆ : 2*q+1≤r)
  rw [Nat.mul_succ,Nat.mul_left_comm q 2] at h₇
  rw [Nat.succ_mul,Nat.mul_assoc] at h₈
  have h₉ := four_upper sevenPrime hq hr hs (Nat.le_trans hm
    (Nat.mul_le_mul_right _ (by omega : c≤b+c)))
  obtain ⟨he,hf⟩ := hv n (q*r) (q*s) (r*s) (q*(r*s)) h (by omega) (by omega)
    (by omega) h₄ (by omega) hk.five hk.six hk.seven hk.nine hk.eight hk.ten hk.last h₉
  have hx := Nat.le_trans (h.odd_divisor (by omega : 1<7*(q*r))
    (show ¬2∣7*(q*(r*s)) by
      intro hd
      have h₀ := fix_three_dvd hq hr hs twoPrime
        ((twoPrime.coprime_of_not_dvd (by decide : ¬2∣7)).dvd_of_dvd_mul_left hd)
      omega)
    ⟨s,by ac_rfl⟩ hn) hc
  exact hu n q r s h hq hr hs hh hi hj (by omega) (by omega) (by omega) (by omega)
    hk.six hk.seven (by omega) hk.nine he hf

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_seven
