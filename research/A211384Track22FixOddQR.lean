import A211384Track22FixAllQR

/-!
# Uniform bound for all odd squarefree products of three primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem small_fix_prime (hp : IsPrime p) (hh : 3≤p) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ 17≤p := by
  have ho := odd_prime_not_even hp hh
  by_cases hs : p=3
  · exact .inl hs
  have ht : ¬3∣p := by
    intro he
    rcases hp.factors 3 he with hf|hf <;> omega
  omega

theorem AboveTwo.no_large_odd_pqr (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r →
      3≤p → p<q → q<r → 2*(p*(q*r))<n → Q 2 (p*(q*r))≤b →
      a (p*(q*r))≤c*modulus (p*(q*r)) → r<w := by
  obtain ⟨i,hi⟩ := hg.no_large_three (b+c)
  obtain ⟨j,hj⟩ := hg.no_large_five (b+c)
  obtain ⟨k,hk⟩ := hg.no_large_seven (b+c)
  obtain ⟨u,hu⟩ := hg.no_large_eleven b c
  obtain ⟨v,hv⟩ := hg.no_large_thirteen b c
  obtain ⟨w,hw⟩ := hg.no_large_pqr b c
  refine ⟨i+j+k+u+v+w,?_⟩
  intro n p q r h hp hq hr hh hl hs hn hc hm
  have hmo : a (p*(q*r))≤(b+c)*modulus (p*(q*r)) :=
    Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))
  have ho := odd_prime_not_even hq (by omega)
  rcases small_fix_prime hp hh with rfl|rfl|rfl|rfl|rfl|he
  · have := hi n q r h hq hr (by omega) hs hn (by omega) hmo
    omega
  · have := hj n q r h hq hr (by omega) hs hn (by omega) hmo
    omega
  · have := hk n q r h hq hr hl hs hn (by omega) hmo
    omega
  · have := hu n q r h hq hr hl hs hn hc hm
    omega
  · have := hv n q r h hq hr hl hs hn hc hm
    omega
  have := hw n p q r h hp hq hr he hl hs hn hc hm
  omega

end A211384Rounding
#print axioms A211384Rounding.small_fix_prime
#print axioms A211384Rounding.AboveTwo.no_large_odd_pqr
