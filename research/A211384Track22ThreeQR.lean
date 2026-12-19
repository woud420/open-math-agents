import A211384Track22NearTriple

/-!
# Eliminating large products of three primes containing three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem square_cancel (hh : 0<x) (ha : x*x≤d*y) (hb : y≤b*(z*x)) :
    x≤d*b*z := by
  apply Nat.le_of_mul_le_mul_right _ hh
  rw [Nat.mul_assoc (d*b),Nat.mul_assoc d]
  exact Nat.le_trans ha (Nat.mul_le_mul_left d hb)

theorem bounded_transfer (ht : 0<q) (hl : q≤w) : Q p q≤a (p*w) := by
  have hh := Nat.le_mul_of_pos_right (Q p q) (positive ht)
  rw [quot] at hh
  exact Nat.le_trans hh (term_mono (Nat.mul_le_mul_left _ hl))

theorem combine_scales (hx : 0<x) (hy : 0<y) (hf : y*y≤d*z)
    (hg : z≤b*(x*y)) (hh : x*x≤d*y ∨ x≤t) : y≤d*b*(d*(d*b)+t) := by
  have hv := square_cancel hy hf hg
  apply Nat.le_trans hv
  apply Nat.mul_le_mul_left
  rcases hh with hm|hm
  · have ht := Nat.le_trans hm (Nat.mul_le_mul_left d hv)
    rw [←Nat.mul_assoc d (d*b)] at ht
    have := Nat.le_of_mul_le_mul_right ht hx
    omega
  omega

theorem AboveTwo.no_large_three (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 5≤q → q<r →
      2*(3*(q*r))<n → Q 2 (3*(q*r))≤b →
      a (3*(q*r))≤b*modulus (3*(q*r)) → r<w := by
  obtain ⟨u,hu⟩ := hg.low_previous b
  obtain ⟨v,hv⟩ := hg.near_tripling b
  obtain ⟨t,ht⟩ := hg.triples (b^5*b*(b^5*(b^5*b)+a (3*v)))
  refine ⟨u+t+5,?_⟩
  intro n q r h hq hr hh hl hn hc hm
  apply Nat.lt_of_not_ge
  intro hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_low h hq hr hh hl hn hc
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have he := hu n _ h (by omega) (by omega) h₄ (no_three_pair threePrime hr)
  have ho := odd_prime_not_even hr (by omega)
  have hf : 6*r≤q*r ∨ q*r=5*r := by
    by_cases hs : q=5
    · exact .inr (by rw [hs])
    exact .inl (Nat.mul_le_mul_right _ (by omega))
  have ha := h.amplify (by omega) (by omega) hn h₂ he (by omega) hc
    (windows_far (by omega) ho hf)
  have hb := three_upper threePrime hq hr hm
  have hd : Q 3 q*Q 3 q≤b^5*Q 3 r ∨ Q 3 q≤a (3*v) := by
    by_cases hs : v≤q
    · exact .inl (hv n q r h hs hq hr hl (by omega) h₁ h₂ h₃ h₄)
    exact .inr (bounded_transfer (by omega) (by omega))
  exact Nat.not_le_of_lt (ht _ (by omega : t≤r))
    (combine_scales (q_pos (by decide) (by omega)) (q_pos (by decide) (by omega)) ha hb hd)

end A211384Rounding
#print axioms A211384Rounding.square_cancel
#print axioms A211384Rounding.bounded_transfer
#print axioms A211384Rounding.combine_scales
#print axioms A211384Rounding.AboveTwo.no_large_three
