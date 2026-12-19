import A211384Track22MixedUniform

/-!
# Uniform alternatives at four distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem FourSupport.extend (hf : FourSupport p q r s x)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s) :
    FourSupport p q r s (p*(q*(r*(s*x)))) := by
  intro d hd he
  have := hd.large
  by_cases h₁ : d∣p
  · have := hp.factors _ h₁; omega
  have h₂ := (hd.coprime_of_not_dvd h₁).dvd_of_dvd_mul_left he
  by_cases h₃ : d∣q
  · have := hq.factors _ h₃; omega
  have h₄ := (hd.coprime_of_not_dvd h₃).dvd_of_dvd_mul_left h₂
  by_cases h₅ : d∣r
  · have := hr.factors _ h₅; omega
  have h₆ := (hd.coprime_of_not_dvd h₅).dvd_of_dvd_mul_left h₄
  by_cases h₇ : d∣s
  · have := hs.factors _ h₇; omega
  exact hf _ hd ((hd.coprime_of_not_dvd h₇).dvd_of_dvd_mul_left h₆)

def MidWindow (k l p q r s : Nat) :=
  17≤p ∧ p≤k ∧ l≤q ∧ 2*p<q ∧ 2*q<r ∧ 2*r<p*q ∧ 2*r<s

theorem AboveTwo.mixed_shape (hg : AboveTwo) (b c : Nat) :
    ∃ k, ∀ l, ∃ w, ∀ n p q r s x, OddBand n b (p*(q*(r*(s*x)))) →
      IsPrime p → IsPrime q → IsPrime r → IsPrime s → p<q → q<r → r<s →
      FourSupport p q r s x → a (p*(q*(r*(s*x))))≤c*modulus (p*(q*(r*(s*x)))) →
      x≤l → w≤p*(q*(r*(s*x))) → MidWindow k l p q r s := by
  obtain ⟨k,hk⟩ := hg.large_no_reset b c
  obtain ⟨i,hi⟩ := hg.odd_small b c
  obtain ⟨j,hj⟩ := hg.mixed_four b c
  refine ⟨k,?_⟩
  intro l
  obtain ⟨u,hu⟩ := hg.mixed_uniform (b+c) k l
  obtain ⟨v,hv⟩ := hg.triples.large_factor b u
  refine ⟨v+i+j,?_⟩
  intro n p q r s x h hp hq hr hs h₁ h₂ h₃ hf hm hx hw
  have h₄ := hf.extend hp hq hr hs
  have h₅ : p≤k := by
    apply Nat.le_of_not_gt
    intro he
    apply Nat.not_lt_of_ge hm (hk _ _ h ?_)
    intro d hd
    have := h₄ _ hd.prime hd.dvd
    omega
  have hd : p∣p*(q*(r*(s*x))) := Nat.dvd_mul_right ..
  have h₆ : 17≤p := by
    have h₇ : ¬2∣p := fun he => h.odd (Nat.dvd_trans he hd)
    have h₈ : ¬3∣p := fun he => Nat.not_lt_of_ge hm
      (hi _ _ h.before (by omega) h.low.2.1 h.odd (.inl (Nat.dvd_trans he hd)) h.low.2.2)
    have h₉ : ¬5∣p := fun he => Nat.not_lt_of_ge hm
      (hi _ _ h.before (by omega) h.low.2.1 h.odd (.inr (Nat.dvd_trans he hd)) h.low.2.2)
    have h₁₀ : ¬(7∣p ∨ 11∣p ∨ 13∣p) := by
      intro he
      apply Nat.not_lt_of_ge hm (hj _ _ h (by omega) ⟨_,_,_,_,h₄⟩ ?_)
      rcases he with he|he|he
      · exact .inl (Nat.dvd_trans he hd)
      · exact .inr (.inl (Nat.dvd_trans he hd))
      exact .inr (.inr (Nat.dvd_trans he hd))
    have := hp.large
    have hc : ∀ t, t≤16 → 1<t → 2∣t ∨ 3∣t ∨ 5∣t ∨ 7∣t ∨ 11∣t ∨ 13∣t := by
      intro t ht
      match t with
      | 0 | 1 => omega
      | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => decide
      | u+17 => omega
    exact Nat.lt_of_not_ge (fun he => by
      rcases hc p he hp.large with hh|hh|hh|hh
      · exact h₇ hh
      · exact h₈ hh
      · exact h₉ hh
      exact h₁₀ hh)
  obtain ⟨d,hd₁,hd₂,hd₃⟩ := hv n _ h.before (by omega) h.low.2.1 h.odd h.low.2.2
  have := h₄ d hd₁ hd₂
  have h₀ : OddBand n (b+c) (p*(q*(r*(s*x)))) :=
    ⟨h.before,⟨h.low.1,h.low.2.1,Nat.le_trans h.low.2.2 (by omega)⟩,h.odd⟩
  exact ⟨h₆,h₅,hu _ _ _ _ _ _ (h₀.fb_scaled hp hq hr hs (by omega) h₁ h₂ h₃ hf
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega)))) h₆ h₅ hx (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.FourSupport.extend
#print axioms A211384Rounding.AboveTwo.mixed_shape
