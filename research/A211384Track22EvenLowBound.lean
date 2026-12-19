import A211384Track22EvenLowGap

/-!
# Removing the lower cutoff on the smaller prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.even_low_small (hg : AboveTwo) (b k : Nat) :
    ∃ w, ∀ n p q, Prior n → IsPrime p → IsPrime q → 3≤p → p≤k →
      2*(2*(p*q))<n → Q 2 (2*(p*q))≤b → a (2*(p*q))≤b*modulus (2*(p*q)) →
      q<w := by
  obtain ⟨w,hw⟩ := hg.even_cost (b*(b*a (2*k)))
  refine ⟨w,?_⟩
  intro n p q h hp hq hl hk hn hc hm
  have ht := Nat.le_trans (three_upper twoPrime hp hq hm)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (bounded_transfer (by omega : 0<p) hk)))
  have he := Nat.mul_le_mul_right (a (p*q)) ht
  have hi := Nat.mul_le_mul_right (a (2*(p*q))) hc
  rw [quot] at hi he
  have hh := Nat.mul_le_mul_right (a q) (Nat.le_trans hi (Nat.mul_le_mul_left b he))
  rw [Nat.mul_assoc b,Nat.mul_assoc b,Nat.mul_assoc b,
    Nat.mul_assoc (a (2*k)), Nat.mul_assoc (a (2*k)),
    Nat.mul_right_comm (Q 2 q),quot,show 2*(2*(p*q))=4*(p*q) by omega] at hh
  have hv := hw n q p h (by have := hq.large;omega) hl (odd_prime_not_even hp hl)
    (by omega) (by rw [Nat.mul_assoc b,Nat.mul_assoc b];exact hh)
  have := Nat.le_mul_of_pos_left q (by omega : 0<p)
  omega

theorem AboveTwo.even_low_bound (hg : AboveTwo) (b c d : Nat) :
    ∃ w, ∀ n p q, Prior n → IsPrime p → IsPrime q → 3≤p → p<q → w≤q →
      2*(2*(p*q))<n → Q 2 (2*(p*q))≤b → a (2*(p*q))≤c*modulus (2*(p*q)) →
      d*a (2*q-2)<a (2*q) := by
  obtain ⟨u,hu⟩ := hg.even_low_large (b+c+d)
  obtain ⟨v,hv⟩ := hg.even_low_small (b+c+d) u
  refine ⟨v,?_⟩
  intro n p q h hp hq hl hk hx hn hc hm
  have hh := Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega : c≤b+c+d))
  have ha : u≤p := Nat.le_of_not_lt fun ht =>
    Nat.not_lt_of_ge hx (hv n p q h hp hq hl (by omega) hn (by omega) hh)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : d≤b+c+d))
    (hu n p q h hp hq ha hk hn (by omega) hh)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.even_low_small
#print axioms A211384Rounding.AboveTwo.even_low_bound
