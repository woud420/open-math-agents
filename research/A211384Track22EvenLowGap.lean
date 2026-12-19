import A211384Track22EvenLowBalance

/-!
# Fitting an odd multiple in the interval above the rounded third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem even_low_place (hp : 1<p) (hh : 5*p≤2*q) :
    ∃ k, 0<k ∧ ¬2∣k ∧ k*p≤2*q ∧ 10*q≤7*(k*p) := by
  by_cases he : 2*q≤7*p
  · exact ⟨5,by decide,by decide,hh,by omega⟩
  obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by omega : 0<p) (by omega : 0<(10*q+6)/7)
  exact ⟨k,hk,ho,by omega,by omega⟩

theorem AboveTwo.even_low_gap (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n p q, Prior n → w≤p → p+2≤q → 12*q<n →
      Q 2 (2*p)≤b → Q 2 (2*q)≤b → a (2*q)≤b*a (2*q-2) →
      b^6*Q 2 p<Q 2 q := by
  obtain ⟨u,hu⟩ := hg.triples.isolated (b+b^2)
  obtain ⟨v,hv⟩ := hg (b^9) 15 7 (by decide) (by decide)
  refine ⟨u+v+20,?_⟩
  intro n p q h hp hq hn hc hh hs
  have hi := h.even_low_third (by omega) hn hh hs (by omega : 3*(2*q/3)≤2*q) (by omega)
  have ht : 2*p<q := Nat.lt_of_not_ge fun he =>
    hu n (2*p) (2*q) h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy : 5*p≤2*q := Nat.le_of_not_lt fun he =>
    hu n (2*q/3) (2*p) h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨k,hk,ho,hl,hv'⟩ := even_low_place (by omega) hy
  apply Nat.lt_of_not_ge
  intro he
  exact Nat.not_le_of_lt (hv (2*q/3) (k*p) (by omega) (by omega))
    (h.even_low_cut (by omega) (by omega) hn hh hs he hk ho hl)

theorem AboveTwo.even_low_large (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n p q, Prior n → IsPrime p → IsPrime q → w≤p → p<q →
      2*(2*(p*q))<n → Q 2 (2*(p*q))≤b → a (2*(p*q))≤b*modulus (2*(p*q)) →
      b*a (2*q-2)<a (2*q) := by
  obtain ⟨u,hu⟩ := hg.even_low_gap b
  refine ⟨u+20,?_⟩
  intro n p q h hp hq hh hl hn hc hm
  have ho := odd_prime_not_even hp (by omega)
  have ho' := odd_prime_not_even hq (by omega)
  have hx := Nat.mul_le_mul_right q (by omega : 3≤p)
  have h₁ := h.scale twoPrime (by omega : 1<2*q) (by omega : 0<p) (.inr ho)
    (by rwa [Nat.mul_left_comm p])
  have h₂ := h.scale twoPrime (by omega : 1<2*p) (by omega : 0<q) (.inr ho')
    (by rwa [Nat.mul_left_comm q,Nat.mul_comm q p])
  rw [Nat.mul_left_comm p] at h₁
  rw [Nat.mul_left_comm q,Nat.mul_comm q p] at h₂
  apply Nat.lt_of_not_ge
  intro hs
  exact Nat.not_le_of_lt (hu n p q h (by omega) (by omega) (by omega)
    (Nat.le_trans h₂ hc) (Nat.le_trans h₁ hc) hs)
    (h.even_low_balance hp hq (by omega) hl hn hc hm hs)

end A211384Rounding
#print axioms A211384Rounding.even_low_place
#print axioms A211384Rounding.AboveTwo.even_low_gap
#print axioms A211384Rounding.AboveTwo.even_low_large
