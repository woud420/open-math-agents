import A211384Track22FiveSpace

/-!
# Excluding large products of three primes containing five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.quotients (hg : AboveTwo) (hp : 3≤p) (b : Nat) :
    ∃ t, ∀ x, t≤x → b<Q p x := by
  obtain ⟨u,hu⟩ := hg.triples.index b
  refine ⟨u,?_⟩
  intro x hx
  have hi := Nat.lt_of_lt_of_le (hu x hx) (term_mono (Nat.mul_le_mul_right x hp))
  rw [←quot p x] at hi
  exact Nat.lt_of_mul_lt_mul_right hi

theorem AboveTwo.no_large_five (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 7≤q → q<r →
      2*(5*(q*r))<n → Q 2 (5*(q*r))≤b →
      a (5*(q*r))≤b*modulus (5*(q*r)) → r<w := by
  obtain ⟨v,hv⟩ := hg.spacing_five b
  obtain ⟨t,ht⟩ := hg.quotients (by decide : 3≤5) (b^3*b*(b^3*(b^3*b)+a (5*v)))
  refine ⟨t+20,?_⟩
  intro n q r h hq hr hh hl hn hc hm
  apply Nat.lt_of_not_ge
  intro hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_grid_low h fivePrime hq hr (by decide) (by omega) hl hn hc
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have ha := h.five_transfer (by omega) (by omega) hn h₂ hc (fits_product (by omega) hh)
  have hb := three_upper fivePrime hq hr hm
  have hd : Q 5 q*Q 5 q≤b^3*Q 5 r ∨ Q 5 q≤a (5*v) := by
    by_cases hs : v≤q
    · exact .inl (h.five_transfer (by omega) (by omega) (by omega) h₁ h₄
        (hv n q r h hs hl hq hr (by omega) h₁ h₂ h₃ h₄))
    exact .inr (bounded_transfer (by omega) (by omega))
  exact Nat.not_le_of_lt (ht _ (by omega : t≤r))
    (combine_scales (q_pos (by decide) (by omega)) (q_pos (by decide) (by omega)) ha hb hd)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.quotients
#print axioms A211384Rounding.AboveTwo.no_large_five
