import A211384Track22FourBoundScaledThird

/-!
# A uniform bound on the largest prime when thirteen is least
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_scaled_last (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 13 q r s x → s<w := by
  obtain ⟨u,hu⟩ := hg.fb_scaled_third b
  obtain ⟨v,hv⟩ := hg.triples.high (b^13)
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
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 13+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at h₄
  have hn := f.below
  have h₅ : 2*(q*(s*x))<r*(s*x) := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) f.mid f.last
  have h₆ : 2*(13*(r*(s*x)))<q*(r*(s*x)) := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) f.plast f.top
  rw [←Nat.mul_assoc] at h₅ h₆
  have h₇ := Nat.lt_of_mul_lt_mul_right h₅
  have h₈ := Nat.lt_of_mul_lt_mul_right h₆
  have h₉ := Nat.mul_le_mul_right (s*x) (by omega : 2*q+1≤r)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₉
  have h₁₀ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 26≤q)
  have h₁₁ := h.fb_thirteen_full (by omega : 1000≤r*(s*x)) h₁₀
    (by omega) f.last f.top f.endpoint
  have h₁₂ := fb_small_six (q_pos (by decide) (by omega)) h₁₁ f.price
  have h₁₃ : 29≤q := by
    have := odd_prime_not_even f.hq (by omega)
    have h₁₄ : q≠27 := by
      intro he
      rcases f.hq.factors 3 (by rw [he];decide) with hk|hk <;> omega
    omega
  have h₁₄ := Nat.mul_le_mul_right (s*x) h₁₃
  have h₁₅ : q*(s*x)≤31*(s*x) ∨ 33*(s*x)≤q*(s*x) := by
    have := odd_prime_not_even f.hq (by omega)
    by_cases hh : q≤31
    · exact .inl (Nat.mul_le_mul_right _ hh)
    exact .inr (Nat.mul_le_mul_right _ (by omega))
  have h₁₆ := Nat.mul_le_mul (by omega : q≤u) (by omega : r≤u)
  have h₁₇ := Nat.mul_le_mul_right x (by omega : 10000*(q*r)≤s)
  simp only [Nat.mul_assoc] at h₁₇
  have h₁₈ := Nat.le_mul_of_pos_right q (Nat.mul_pos (by omega : 0<r) hx)
  obtain ⟨i,hi'⟩ := high_exists (by omega : 1<v+2)
  have hi'' := hi'.bound
  exact Nat.not_le_of_lt (hv _ _ (by omega) hi')
    (h.fb_small_cost (by omega : 1<q*(r*x)) hi'.large h₁₇ (by omega) h₁₄ h₁₅
      (by omega) (by omega) f.first f.small f.psmall f.mid f.last f.plast h₁₂)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_scaled_last
