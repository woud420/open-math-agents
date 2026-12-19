import A211384Track22OffsetLSeventeenLast
import A211384Track22FourBoundMixedTotal

/-!
# Seventeen at any multiplicity on up to four prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.mixed_seventeen (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → FourOrLess y → 17∣y → c*modulus y<a y := by
  obtain ⟨i,hi⟩ := hg.mixed_four b c
  obtain ⟨v,hv⟩ := hg.four_list_seventeen b c
  obtain ⟨u,hu⟩ := hg.odd_four_distinct b c
  refine ⟨u+v+i,?_⟩
  intro n y h hy he hd
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨p,q,r,s,hp,hq,hr,hs,h₀,h₁,h₂,h₃,h₄⟩ :=
    hu n y h.before (by omega) h.low.2.1 h.odd h.low.2.2 hm
  have hf := he.covers hp hq hr hs h₁ h₂ h₃
  have hh := hf _ seventeenPrime hd
  have ho := odd_prime_not_even hp.prime (by omega)
  have h₅ : p=17 := by
    have hl : ¬(7∣y ∨ 11∣y ∨ 13∣y) := fun hh =>
      Nat.not_lt_of_ge hm (hi _ _ h (by omega) he hh)
    have h₆ : p≠9 := fun he => by have := hp.prime.factors 3 (by rw [he];decide);omega
    have h₇ : p≠15 := fun he => by have := hp.prime.factors 3 (by rw [he];decide);omega
    have h₈ : p≠7 := fun he => hl (.inl (he ▸ hp.dvd))
    have h₉ : p≠11 := fun he => hl (.inr (.inl (he ▸ hp.dvd)))
    have h₁₀ : p≠13 := fun he => hl (.inr (.inr (he ▸ hp.dvd)))
    omega
  subst p
  obtain ⟨x,hx⟩ := h₄
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have ht : FourSupport 17 q r s x := fun d hd he =>
    hf _ hd (Nat.dvd_trans he (by rw [hx,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc];exact Nat.dvd_mul_left ..))
  subst y
  have := hv n q r s x h hq.prime hr.prime hs.prime h₁ h₂ h₃ ht hm
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mixed_seventeen
