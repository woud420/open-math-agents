import A211384Track22FourOddAway

/-!
# A doubling gap between low prime factors and a lower bound on transferred quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fo_double (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime r → 7≤p → p<q → q<r →
      w≤q → 2*(p*r)<n → Q 2 q≤b → Q 2 r≤b → Q 2 (p*q)≤b → Q 2 (p*r)≤b →
      2*q+3≤r := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨s,hs⟩ := hg.low_previous b
  refine ⟨u+s,?_⟩
  intro n p q r h hr hh hl hi ht hn h₁ h₂ h₃ h₄
  have h₅ := Nat.le_mul_of_pos_left r (by omega : 0<p)
  have h₆ := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have h₇ := Nat.mul_le_mul_left p (by omega : q+1≤r)
  rw [Nat.mul_add,Nat.mul_one] at h₇
  have h₀ : 2*q<r := Nat.lt_of_not_ge fun he =>
    hu n (p*q) (p*r) h (by omega) (by omega)
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left p he) hn h₃ h₄
  have hu' := hs n r h (by omega) (by omega) h₂ (no_three_prime hr)
  have hv' : 2*q<r-1 := Nat.lt_of_not_ge fun he =>
    hu n q (r-1) h (by omega) (by omega) he (by omega) h₁ hu'
  have hw' := odd_prime_not_even hr (by omega)
  omega

theorem AboveTwo.fo_separate (hg : AboveTwo) (b k : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → 7≤p → p<q → w≤q → 2*q+3≤r →
      2*(p*r)<n → Q 2 q≤b → Q 2 r≤b → Q 2 (p*r)≤b →
      b^k*Q p q<Q p r := by
  obtain ⟨v,hv⟩ := hg.triples (b^(k+4))
  obtain ⟨t,ht⟩ := hg (b^(k+2)) 51 25 (by decide) (by decide)
  refine ⟨100+v+t,?_⟩
  intro n p q r h hp hh hl hu hk hn h₁ h₂ h₄
  apply Nat.lt_of_not_ge
  intro hbal
  by_cases ha : FoNear p q r
  · exact Nat.not_le_of_lt (hv q (by omega)) (h.fo_limit hp hh (by omega) hl hk ha hn
      h₁ h₂ h₄ hbal)
  obtain ⟨z,hz,hz',h₉⟩ := h.fo_away hh (odd_prime_not_even hp (by omega)) hl ha hn
    h₁ h₄ hbal
  exact Nat.not_le_of_lt (ht z (2*(p*r)) (by omega) (by omega)) h₉

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fo_double
#print axioms A211384Rounding.AboveTwo.fo_separate
