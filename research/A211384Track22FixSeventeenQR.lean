import A211384Track22FixSeventeenClose

/-!
# Bounding all jumps at products 17qr
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.no_large_seventeen (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r, Prior n → IsPrime q → IsPrime r → 17<q → q<r →
      2*(17*(q*r))<n → Q 2 (17*(q*r))≤b →
      a (17*(q*r))≤c*modulus (17*(q*r)) → r<w := by
  obtain ⟨u,hu⟩ := hg.triples.isolated (b+c)
  obtain ⟨v,hv⟩ := hg.triples ((b+c)^10)
  obtain ⟨t,ht⟩ := hg ((b+c)^8) 34 16 (by decide) (by decide)
  obtain ⟨s,hs⟩ := hg.low_previous (b+c)
  obtain ⟨w,hw⟩ := hg.fix_small b c (10000+u+v+s)
  refine ⟨w+t,?_⟩
  intro n q r h hq hr hh hl hn hc hm
  apply Nat.lt_of_not_ge
  intro he
  have hx : 10000+u+v+s<q := Nat.lt_of_not_ge fun hi => Nat.not_lt_of_ge (by omega)
    (hw n 17 q r h seventeenPrime hq hr (by decide) hh hl hi hn hc hm)
  have hm' : a (17*(q*r))≤(b+c)*modulus (17*(q*r)) :=
    Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))
  by_cases hj : 3*q≤r
  · exact Nat.not_le_of_lt (ht (16*r) (34*r) (by omega) (by omega))
      (h.fix_seventeen_away hq hr (by omega) hj hn (by omega) hm')
  obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_grid_low h seventeenPrime hq hr (by decide)
    (by omega) hl hn hc
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₅ : 2*q<r := Nat.lt_of_not_ge fun he =>
    hu n (17*q) (17*r) h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₆ := hs n r h (by omega) (by omega) (by omega) (no_three_prime hr)
  have h₇ : 2*q<r-1 := Nat.lt_of_not_ge fun he =>
    hu n q (r-1) h (by omega) (by omega) he (by omega) (by omega) h₆
  have ho := odd_prime_not_even hr (by omega)
  exact Nat.not_le_of_lt (hv q (by omega))
    (h.fix_seventeen_limit hq hr (by omega) (by omega) (by omega) hn (by omega) hm')

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.no_large_seventeen
