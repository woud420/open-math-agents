import A211384Track22FourBoundScaledSevenThird

/-!
# A bound for the largest prime when seven is least
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_scaled_seven_last (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 7 q r s x → s<w := by
  obtain ⟨u,hu⟩ := hg.fb_scaled_seven_third b
  obtain ⟨v,hv⟩ := hg.triples.high (b^11)
  obtain ⟨t,ht⟩ := hg.triples.isolated b
  refine ⟨10000*(u*u)+10000*(v+2)+t,?_⟩
  intro n q r s x f
  apply Nat.lt_of_not_ge
  intro hw
  have hq := f.hi
  have hi := f.hj
  have hj := f.hk
  have hr := hu n q r s x f
  have hx := f.hx
  have h := f.before
  have h₁ := Nat.le_mul_of_pos_right s hx
  have h₂ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<q)
  have h₃ := Nat.mul_le_mul_right (s*x) (by omega : q+1≤r)
  rw [Nat.add_mul,Nat.one_mul] at h₃
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 7+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at h₄
  have hn := f.below
  have h₅ : 2*(q*(s*x))<r*(s*x) := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) f.mid f.last
  have h₆ : 2*(7*(r*(s*x)))<q*(r*(s*x)) := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) f.plast f.top
  rw [←Nat.mul_assoc] at h₅ h₆
  have h₇ := Nat.lt_of_mul_lt_mul_right h₅
  have h₈ := Nat.lt_of_mul_lt_mul_right h₆
  have h₉ := Nat.mul_le_mul_right (s*x) (by omega : 2*q+1≤r)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₉
  have h₁₀ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 14≤q)
  have h₁₁ := h.fb_square (by omega : 1000≤r*(s*x)) h₁₀
    (by omega) f.last f.top f.endpoint
  have h₁₂ := fb_seven_small_five (q_pos (by decide) (by omega)) h₁₁ f.price
  have h₁₃ : 17≤q := by
    have := odd_prime_not_even f.hq (by omega)
    have h₁₄ : q≠15 := by
      intro he
      rcases f.hq.factors 3 (by rw [he];decide) with hk|hk <;> omega
    omega
  have h₁₄ := Nat.mul_le_mul_right (s*x) h₁₃
  have h₁₅ : 2*(r*(s*x))≤5*(q*(s*x)) ∨ 5*(q*(s*x))+10≤2*(r*(s*x)) := by
    by_cases hh : 2*r≤5*q
    · have := Nat.mul_le_mul_right (s*x) hh
      rw [Nat.mul_assoc,Nat.mul_assoc] at this
      exact .inl this
    have := Nat.mul_le_mul_right (s*x) (by omega : 5*q+1≤2*r)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at this
    exact .inr (by omega)
  have h₁₆ := Nat.mul_le_mul (by omega : q≤u) (by omega : r≤u)
  have h₁₇ := Nat.mul_le_mul_right x (by omega : 10000*(q*r)≤s)
  simp only [Nat.mul_assoc] at h₁₇
  have h₁₈ := Nat.le_mul_of_pos_right q (Nat.mul_pos (by omega : 0<r) hx)
  obtain ⟨i,hi'⟩ := high_exists (by omega : 1<v+2)
  have hi'' := hi'.bound
  exact Nat.not_le_of_lt (hv _ _ (by omega) hi')
    (h.fb_seven_small_cost (by omega : 1<q*(r*x)) hi'.large h₁₇ (by omega) h₁₄ (by omega) h₁₅
      (by omega) f.first f.small f.psmall f.mid f.plast h₁₂)

theorem AboveTwo.four_list_seven (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s x, OddBand n b (7*(q*(r*(s*x)))) →
      IsPrime q → IsPrime r → IsPrime s → 7<q → q<r → r<s → FourSupport 7 q r s x →
      a (7*(q*(r*(s*x))))≤c*modulus (7*(q*(r*(s*x)))) → 7*(q*(r*(s*x)))<w :=
  hg.fb_scaled_bound sevenPrime (by decide) b c (hg.fb_scaled_seven_last (b+c))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_scaled_seven_last
#print axioms A211384Rounding.AboveTwo.four_list_seven
