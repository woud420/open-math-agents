import A211384Track22FourOddReduce

/-!
# Only squarefree products with a bounded smallest prime can remain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

def FoSurvivor (l x : Nat) :=
  ∃ i j k m, IsPrime i ∧ IsPrime j ∧ IsPrime k ∧ IsPrime m ∧ 7≤i ∧
    i<l ∧ i<j ∧ j<k ∧ k<m ∧ x=i*(j*(k*m))

theorem AboveTwo.four_odd (hg : AboveTwo) (b c : Nat) :
    ∃ w l, ∀ n p q r s, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      3≤p → 3≤q → 3≤r → 3≤s → w≤p*(q*(r*s)) → 2*(p*(q*(r*s)))<n →
      Q 2 (p*(q*(r*s)))≤b → a (p*(q*(r*s)))≤c*modulus (p*(q*(r*s))) →
      FoSurvivor l (p*(q*(r*s))) := by
  obtain ⟨u,hu⟩ := hg.distinct (b+c)
  obtain ⟨v,hv⟩ := hg.fo_supported_bound b c
  obtain ⟨t,ht⟩ := hg.odd_small b c
  obtain ⟨l,hl⟩ := hg.four_odd_least b c
  refine ⟨u+v+t,l,?_⟩
  intro n p q r s h hp hq hr hs hh hi hj hk hw hn hc hm
  obtain ⟨i,j,k,m,h₁,h₂,h₃,h₄,ho,h₅,h₆,h₇,he⟩ := fo_four_order hp hq hr hs hh hi hj hk
  rw [he] at hw hn hc hm ⊢
  have hd := hu n _ h (by omega) hn (by omega) (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega)))
  rcases hd.fo_cases h₁ h₂ h₃ h₄ h₅ h₆ h₇ with ⟨ha,hb,hh'⟩|⟨ha,hb,hh'⟩|⟨ha,hb,hh'⟩|⟨ha,hb,hh'⟩
  · have h₈ : 7≤i := by
      apply Nat.le_of_not_lt
      intro h₈
      have ha' := odd_prime_not_even h₁ ho
      have ho' : ¬2∣i*(j*(k*m)) := by
        intro hs'
        have := fix_three_dvd h₂ h₃ h₄ twoPrime
          ((twoPrime.coprime_of_not_dvd ha').dvd_of_dvd_mul_left hs')
        omega
      have h₉ : 3∣i*(j*(k*m)) ∨ 5∣i*(j*(k*m)) := by
        rcases (by omega : i=3 ∨ i=5) with he'|he' <;> subst i
        · exact .inl (Nat.dvd_mul_right ..)
        · exact .inr (Nat.dvd_mul_right ..)
      exact Nat.not_le_of_lt (ht n _ h (by omega) hn ho' h₉ hc) hm
    exact ⟨i,j,k,m,h₁,h₂,h₃,h₄,h₈,hl n _ _ _ _ h h₁ h₂ h₃ h₄ ha hb hh' hn hc hm,
      ha,hb,hh',rfl⟩
  · have he' : i*(j*(k*m))=j*(k*(m*i)) := by ac_rfl
    rw [he'] at hw hn hc hm
    exact False.elim (Nat.not_le_of_lt (hv n j k m i h h₂ h₃ h₄ (by omega)
      hb hh' (.inl ha) (by omega) hn hc) hm)
  · have he' : i*(j*(k*m))=i*(j*(m*k)) := by ac_rfl
    rw [he'] at hw hn hc hm
    exact False.elim (Nat.not_le_of_lt (hv n i j m k h h₁ h₂ h₄ ho
      ha (by omega) (.inr (.inl hb.symm)) (by omega) hn hc) hm)
  exact False.elim (Nat.not_le_of_lt (hv n i j k m h h₁ h₂ h₃ ho
    ha hb (.inr (.inr hh'.symm)) (by omega) hn hc) hm)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.four_odd
