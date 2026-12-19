import A211384Track22FixClose

/-!
# Bounding all jumps at products 11qr
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.no_large_eleven (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 11<q → q<r →
      2*(11*(q*r))<n → Q 2 (11*(q*r))≤b →
      a (11*(q*r))≤c*modulus (11*(q*r)) → r<w := by
  obtain ⟨u,hu⟩ := hg.fix_eleven_gap (b+c)
  obtain ⟨v,hv⟩ := hg.triples ((b+c)^9)
  obtain ⟨t,ht⟩ := hg ((b+c)^8) 22 9 (by decide) (by decide)
  obtain ⟨w,hw⟩ := hg.fix_small b c (22000+u+v)
  refine ⟨w+t,?_⟩
  intro n q r h hq hr hh hl hn hc hm
  apply Nat.lt_of_not_ge
  intro he
  have hx : 22000+u+v<q := Nat.lt_of_not_ge fun hi => Nat.not_lt_of_ge (by omega)
    (hw n 11 q r h elevenPrime hq hr (by decide) hh hl hi hn hc hm)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_grid_low h elevenPrime hq hr (by decide)
    (by omega) hl hn hc
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have hj := hu n q r h (by omega) hl hr (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm' : a (11*(q*r))≤(b+c)*modulus (11*(q*r)) :=
    Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))
  rcases hj with hs|⟨hs,hk⟩
  · exact Nat.not_le_of_lt (ht (9*r) (22*r) (by omega) (by omega))
      (h.fix_eleven_away hq hr (by omega) hs hn (by omega) hm')
  exact Nat.not_le_of_lt (hv q (by omega))
    (h.fix_eleven_close hq hr (by omega) hl hs hk hn (by omega) hm')

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.no_large_eleven
