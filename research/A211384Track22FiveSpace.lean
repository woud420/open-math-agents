import A211384Track22FivePlace

/-!
# Excluding the short interval by spacing modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.spacing_five (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r, Prior n → w≤q → q<r → IsPrime q → IsPrime r → 2*(5*r)<n →
      Q 2 q≤b → Q 2 r≤b → Q 2 (5*q)≤b → Q 2 (5*r)≤b → fits_five q r := by
  obtain ⟨u,hu⟩ := hg.low_previous b
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  refine ⟨60+u+2*v,?_⟩
  intro n q r h hh hl _hq hr hn h₁ h₂ h₃ h₄
  have hi : 2*q<r := Nat.lt_of_not_ge fun he =>
    hv n (5*q) (5*r) h (by omega) (by omega) (by omega) hn h₃ h₄
  have hs : 5*q<2*r := by
    apply Nat.lt_of_not_ge
    intro he
    have ho : ¬3∣r := by intro h;rcases hr.factors 3 h with h|h <;> omega
    by_cases ht : 3∣r-1
    · have ha := hu n r h (by omega) (by omega) h₂ (no_three_prime hr)
      have hb := h.low_div ht (by decide) (by omega) (by omega) ha
      exact hv n ((r-1)/3) q h (by omega) (by omega) (by omega) (by omega) hb h₁
    have ha := hu n (5*r) h (by omega) hn h₄ (no_three_pair fivePrime hr)
    have hx : r%3=2 := by omega
    have hy : 3∣5*r-1 := ⟨5*(r/3)+3,by omega⟩
    have hb := h.low_div hy (by decide) (by omega) (by omega) ha
    exact hv n ((5*r-1)/3) (5*q) h (by omega) (by omega) (by omega) (by omega) hb h₃
  by_cases ht : 10*q≤r
  · exact fits_big (by omega) ht
  have h₅ : 5*q<r+4 := Nat.lt_of_not_ge fun he =>
    hv n r (5*q) h (by omega) he (by omega) (by omega) h₂ h₃
  have h₆ : r<5*q+4 := Nat.lt_of_not_ge fun he =>
    hv n (5*q) r h (by omega) he (by omega) (by omega) h₃ h₂
  exact fits_close (by omega) (by omega) (by omega)

theorem odd_grid_low (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hs : 3≤p) (hh : 3≤q) (hl : q<r)
    (hn : 2*(p*(q*r))<n) (hc : Q 2 (p*(q*r))≤b) :
    Q 2 q≤b ∧ Q 2 r≤b ∧ Q 2 (p*q)≤b ∧ Q 2 (p*r)≤b := by
  have ho := odd_prime_not_even hq hh
  have ho' := odd_prime_not_even hr (by omega)
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₁ := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have h₂ := Nat.le_mul_of_pos_left r (by omega : 0<p)
  have h₃ := Nat.mul_le_mul_left p hi
  have h₄ := Nat.mul_le_mul_left p (by omega : q≤r)
  have hv := h.scale twoPrime (by omega : 1<p*r) (by omega : 0<q) (.inr ho)
    (by rw [Nat.mul_left_comm q p];exact hn)
  have hu := h.scale twoPrime (by omega : 1<p*q) (by omega : 0<r) (.inr ho')
    (by rw [Nat.mul_left_comm r p,Nat.mul_comm r q];exact hn)
  rw [Nat.mul_left_comm q p] at hv
  rw [Nat.mul_left_comm r p,Nat.mul_comm r q] at hu
  have hw := Nat.le_trans hv hc
  have ht := Nat.le_trans hu hc
  have h₀ := odd_prime_not_even hp hs
  exact ⟨Nat.le_trans (h.scale twoPrime (by omega : 1<q) (by omega : 0<p)
    (.inr h₀) (by omega)) ht,
    Nat.le_trans (h.scale twoPrime (by omega : 1<r) (by omega : 0<p)
    (.inr h₀) (by omega)) hw,ht,hw⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.spacing_five
#print axioms A211384Rounding.odd_grid_low
