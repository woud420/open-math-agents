import A211384Track22SevenAway

/-!
# Excluding all sufficiently large jumps at products 7qr
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.seven_prime_gap (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n q r, Prior n → t≤q → q<r → IsPrime r → 2*(7*r)<n →
      Q 2 q≤b → Q 2 r≤b → Q 2 (7*q)≤b → Q 2 (7*r)≤b →
      2*q+3≤r ∧ (2*r≤7*q ∨ (7*q≤r+3 ∧ (14*q≤r ∨ r≤7*q+3))) := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.low_previous b
  refine ⟨u+v+20,?_⟩
  intro n q r h hq hl hr hn h₁ h₂ h₃ h₄
  have ht : 2*q<r := Nat.lt_of_not_ge fun he =>
    hu n (7*q) (7*r) h (by omega) (by omega) (by omega) hn h₃ h₄
  have he := hv n r h (by omega) (by omega) h₂ (no_three_prime hr)
  have hm : 2*q<r-1 := Nat.lt_of_not_ge fun hh =>
    hu n q (r-1) h (by omega) (by omega) hh (by omega) h₁ he
  have ho := odd_prime_not_even hr (by omega)
  refine ⟨by omega,?_⟩
  by_cases hs : 2*r≤7*q
  · exact .inl hs
  right
  constructor
  · exact Nat.le_of_not_lt fun hh =>
      hu n r (7*q) h (by omega) (by omega) (by omega) (by omega) h₂ h₃
  by_cases hw : 14*q≤r
  · exact .inl hw
  exact .inr (Nat.le_of_not_lt fun hh =>
    hu n (7*q) r h (by omega) (by omega) (by omega) (by omega) h₃ h₂)

theorem AboveTwo.no_large_seven (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 7<q → q<r →
      2*(7*(q*r))<n → Q 2 (7*(q*r))≤b →
      a (7*(q*r))≤b*modulus (7*(q*r)) → r<w := by
  obtain ⟨u,hu⟩ := hg.seven_prime_gap b
  obtain ⟨v,hv⟩ := hg.quotients (by decide : 3≤7) (b^22)
  obtain ⟨t,ht⟩ := hg (b^7) 7 3 (by decide) (by decide)
  obtain ⟨w,hw⟩ := hg.small_q b (320+u+v)
  refine ⟨t+w,?_⟩
  intro n q r h hq hr hh hl hn hc hm
  apply Nat.lt_of_not_ge
  intro he
  have hx : 320+u+v<q := Nat.lt_of_not_ge fun hi => Nat.not_le_of_lt
    (hw n q r h hq hr hh hl hi hn hc hm) (by omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_grid_low h sevenPrime hq hr (by decide) (by omega) hl hn hc
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  obtain ⟨h₅,h₆⟩ := hu n q r h (by omega) hl hr (by omega) h₁ h₂ h₃ h₄
  by_cases hs : 2*r≤7*q
  · exact Nat.not_le_of_lt (hv q (by omega))
      (h.seven_close hq hr (by omega) h₅ hn hc hm hs)
  obtain ⟨hs',hx'⟩ := h₆.resolve_left hs
  obtain ⟨k,hk,ho,ha,hb⟩ := away_placement (by omega : 100≤q) (by omega) hs' hx'
  have hh' := h.seven_balance hq hr (by omega) hl hn hc hm
  exact Nat.not_le_of_lt (ht (6*r) (14*r) (by omega) (by omega))
    (h.away_seven hq.large hr.large (by omega) h₁ h₄ ho hk ha hb hh'.1)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.seven_prime_gap
#print axioms A211384Rounding.AboveTwo.no_large_seven
