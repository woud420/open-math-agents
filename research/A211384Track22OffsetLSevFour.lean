import A211384Track22OffsetLSevRule

/-!
# Any large low multiple of seventeen with a bounded greedy multiplier needs five distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.off_seventeen_four (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → FourOrLess y →
      17∣y → c*modulus y<a y := by
  obtain ⟨u,hu⟩ := hg.odd_four_distinct b c
  obtain ⟨v,hv⟩ := hg.four_list_seventeen b c
  obtain ⟨i,hi⟩ := hg.mixed_four b c
  refine ⟨u+v+i,?_⟩
  intro n y h hy he hd
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨p,q,r,s,hp,hq,hr,hs,h₀,h₁,h₂,h₃,h₄⟩ :=
    hu n y h.before (by omega) h.low.2.1 h.odd h.low.2.2 hm
  have hf := he.covers hp hq hr hs h₁ h₂ h₃
  have h₅ : p≤17 := by have := hf _ seventeenPrime hd;omega
  have h₆ := odd_prime_not_even hp.prime (by omega)
  have h₇ : p≠9 ∧ p≠15 := by
    constructor <;> intro he <;>
      have := hp.prime.factors 3 (by rw [he];decide) <;> omega
  have h₈ : p=17 := by
    apply Classical.byContradiction
    intro hh
    apply Nat.not_le_of_lt (hi n y h (by omega) he _) hm
    rcases (by omega : p=7 ∨ p=11 ∨ p=13) with rfl|rfl|rfl
    · exact .inl hp.dvd
    · exact .inr (.inl hp.dvd)
    exact .inr (.inr hp.dvd)
  obtain ⟨x,hx⟩ := h₄
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have ht : FourSupport p q r s x := fun d hd he =>
    hf _ hd (Nat.dvd_trans he (by rw [hx,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
                                  exact Nat.dvd_mul_left ..))
  subst y
  subst p
  have := hv n q r s x h hq.prime hr.prime hs.prime h₁ h₂ h₃ ht hm
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.off_seventeen_four
