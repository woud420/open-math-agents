import A211384Track22FixAway

/-!
# Spacing places the remaining ratio near three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.fix_eleven_gap (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r, Prior n → w≤q → q<r → IsPrime r → 2*(11*r)<n →
      Q 2 q≤b → Q 2 r≤b → Q 2 (11*q)≤b → Q 2 (11*r)≤b →
      9*q≤r ∨ 11*q≤4*r ∧ r≤4*q := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.low_previous b
  refine ⟨3*u+v+100,?_⟩
  intro n q r h hh hl hr hn h₁ h₂ h₃ h₄
  have hi : 2*q<r := Nat.lt_of_not_ge fun he =>
    hu n (11*q) (11*r) h (by omega) (by omega) (by omega) hn h₃ h₄
  by_cases hf : 9*q≤r
  · exact .inl hf
  have hs : 2*r<11*q := Nat.lt_of_not_ge fun he =>
    hu n r (11*q) h (by omega) (by omega) (by omega) (by omega) h₂ h₃
  right
  have hj (p : Nat) (hp : 0<p) (ht : 3∣p*r-1) (hq : Q 2 (p*q)≤b)
      (hr' : Q 2 (p*r)≤b) (hn' : 2*(p*r)<n) (hc : ¬ThreeDistinct (p*r)) :
      11*q≤4*r ∧ r≤4*q := by
    have h₅ := Nat.le_mul_of_pos_left r hp
    have h₆ := Nat.le_mul_of_pos_left q hp
    have h₇ := Nat.mul_le_mul_left p (Nat.le_of_lt hi)
    have h₈ := Nat.mul_le_mul_left p (Nat.le_of_lt hs)
    rw [Nat.mul_left_comm p 2] at h₇ h₈
    rw [Nat.mul_left_comm p 11] at h₈
    have ha := hv n (p*r) h (by omega) hn' hr' hc
    have hb := h.low_div ht (by decide) (by omega) (by omega) ha
    have h₉ : p*q<(p*r-1)/3+4 := Nat.lt_of_not_ge fun he =>
      hu n ((p*r-1)/3) (p*q) h (by omega) he (by omega) (by omega) hb hq
    have h₀ : (p*r-1)/3<p*q+4 := Nat.lt_of_not_ge fun he =>
      hu n (p*q) ((p*r-1)/3) h (by omega) he (by omega) (by omega) hq hb
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hp
      rw [Nat.mul_left_comm p 11,Nat.mul_left_comm p 4]
      omega
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm p 4]
    omega
  have ho : ¬3∣r := by intro hh;rcases hr.factors 3 hh with hh|hh <;> omega
  by_cases ht : 3∣r-1
  · exact hj 1 (by decide) (by rwa [Nat.one_mul]) (by rwa [Nat.one_mul])
      (by rwa [Nat.one_mul]) (by omega) (by rw [Nat.one_mul];exact no_three_prime hr)
  have ht' : r%3=2 := by omega
  exact hj 11 (by decide) ⟨11*(r/3)+7,by omega⟩ h₃ h₄ hn (no_three_pair elevenPrime hr)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fix_eleven_gap
