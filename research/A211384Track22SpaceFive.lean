import A211384Track22Smooth

/-!
# Separation of the prime factors after scaling by one large prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.space_from_previous (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r, Prior n → w≤q → q<r → ¬3∣r → 2*(5*r)<n →
      Q 2 q≤b → Q 2 r≤b → Q 2 (5*q)≤b → Q 2 (5*r)≤b →
      Q 2 (r-1)≤b → Q 2 (5*r-1)≤b → 5*q<2*r := by
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  refine ⟨60+2*v,?_⟩
  intro n q r h hh hl ho hn h₁ _h₂ h₃ h₄ ha ha'
  have hi : 2*q<r := Nat.lt_of_not_ge fun he =>
    hv n (5*q) (5*r) h (by omega) (by omega) (by omega) hn h₃ h₄
  apply Nat.lt_of_not_ge
  intro he
  by_cases ht : 3∣r-1
  · have hb := h.low_div ht (by decide) (by omega) (by omega) ha
    exact hv n ((r-1)/3) q h (by omega) (by omega) (by omega) (by omega) hb h₁
  have hx : r%3=2 := by omega
  have hy : 3∣5*r-1 := ⟨5*(r/3)+3,by omega⟩
  have hb := h.low_div hy (by decide) (by omega) (by omega) ha'
  exact hv n ((5*r-1)/3) (5*q) h (by omega) (by omega) (by omega) (by omega) hb h₃

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.space_from_previous
