import A211384Track22TripleCost

/-!
# Tripling at one prime controls tripling at a larger prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.near_tripling (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r, Prior n → w≤q → IsPrime q → IsPrime r → q<r → 2*(3*r)<n →
      Q 2 q≤b → Q 2 r≤b → Q 2 (3*q)≤b → Q 2 (3*r)≤b →
      Q 3 q*Q 3 q≤b^5*Q 3 r := by
  obtain ⟨t,ht⟩ := hg.low_previous b
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  refine ⟨20+t+u,?_⟩
  intro n q r h hw hq hr hl hn h₁ h₂ h₃ h₄
  have ho := odd_prime_not_even hq (by omega)
  have ho' := odd_prime_not_even hr (by omega)
  have he := ht n _ h (by omega) (by omega) h₃ (no_three_pair threePrime hq)
  have ha := ht n _ h (by omega) (by omega) h₂ (no_three_prime hr)
  have hy : 2*q<r := by
    apply Nat.lt_of_not_ge
    intro hh
    exact hu n (3*q) (3*r) h (by omega) (by omega) (by omega) hn h₃ h₄
  by_cases hs : 6*q≤r
  · exact h.amplify (by omega) (by omega) hn h₁ he (by omega) h₄
      (windows_far (by omega) ho (.inl hs))
  have hv : r<3*q+4 := Nat.lt_of_not_ge fun hh =>
    hu n (3*q) r h (by omega) hh (by omega) (by omega) h₃ h₂
  have hi : 3*q<r+4 := Nat.lt_of_not_ge fun hh =>
    hu n r (3*q) h (by omega) hh (by omega) (by omega) h₂ h₃
  have hc : r≠3*q := by
    intro hh
    have := (hr.factors 3 ⟨q,hh⟩).resolve_left (by decide)
    omega
  have hz : r=3*q-2 ∨ r=3*q+2 := by omega
  rcases hz with hz|hz
  · rw [hz,show 3*q-2-1=3*q-3 by omega] at ha
    exact h.amplify (by omega) (by omega) hn h₁ ha (by omega) h₄
      (by rw [hz];exact windows_below (by omega) hq)
  exact h.amplify (by omega) (by omega) hn h₁ he (by omega) h₄
    (by rw [hz];exact windows_above (by omega) ho)

theorem four_low (h : Prior n) (hq : IsPrime q) (hr : IsPrime r) (hh : 5≤q) (hl : q<r)
    (hn : 2*(3*(q*r))<n) (hc : Q 2 (3*(q*r))≤b) :
    Q 2 q≤b ∧ Q 2 r≤b ∧ Q 2 (3*q)≤b ∧ Q 2 (3*r)≤b := by
  have ho := odd_prime_not_even hq (by omega)
  have ho' := odd_prime_not_even hr (by omega)
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have hv := h.scale twoPrime (by omega : 1<3*r) (by omega : 0<q) (.inr ho)
    (by rw [Nat.mul_left_comm q 3];exact hn)
  have hu := h.scale twoPrime (by omega : 1<3*q) (by omega : 0<r) (.inr ho')
    (by rw [Nat.mul_left_comm r 3,Nat.mul_comm r q];exact hn)
  rw [Nat.mul_left_comm q 3] at hv
  rw [Nat.mul_left_comm r 3,Nat.mul_comm r q] at hu
  have hw := Nat.le_trans hv hc
  have hs := Nat.le_trans hu hc
  exact ⟨Nat.le_trans (h.scale twoPrime (by omega : 1<q) (by decide : 0<3)
    (.inr (by decide)) (by omega)) hs,
    Nat.le_trans (h.scale twoPrime (by omega : 1<r) (by decide : 0<3)
    (.inr (by decide)) (by omega)) hw,hs,hw⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.near_tripling
#print axioms A211384Rounding.four_low
