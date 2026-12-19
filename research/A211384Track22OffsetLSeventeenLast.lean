import A211384Track22OffsetLSeventeenSmallEnd

/-!
# Excluding seventeen as the least of four distinct primes with arbitrary multiplicities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.off_seventeen_last (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 17 q r s x → s<w := by
  obtain ⟨u,hu⟩ := hg.off_seventeen_bound b
  obtain ⟨v,hv⟩ := hg.off_seventeen_gap b
  obtain ⟨j,hj⟩ := hg.triples.high (b^17)
  obtain ⟨k,hk⟩ := hg.triples.isolated b
  refine ⟨10000*(j+2)+36*(u*u)+v+k,?_⟩
  intro n q r s x f
  apply Nat.lt_of_not_ge
  intro hw
  have hi := f.hi
  have hl := f.hj
  have hr := hu _ _ _ _ _ f
  have hx := f.hx
  have hn := f.below
  have h₁ := Nat.le_mul_of_pos_right s hx
  have h₂ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<q)
  have h₃ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<r)
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 17+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at h₄
  have h₅ : 2*(17*(r*(s*x)))<q*(r*(s*x)) := Nat.lt_of_not_ge fun he =>
    hk _ _ _ f.before (by omega) (by omega) he (by omega) f.plast f.top
  rw [←Nat.mul_assoc] at h₅
  have h₆ : 35≤q := Nat.lt_of_mul_lt_mul_right h₅
  have h₇ := Nat.le_mul_of_pos_left s (by omega : 0<q)
  have h₈ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
  have h₉ := hv _ q r s f.before f.hr f.hs hi hl (by omega) (by omega)
    (by have := f.grid.below;omega) f.grid.six f.grid.seven f.grid.nine f.grid.eight
  have h₁₀ := Nat.mul_le_mul_right (s*x) (Nat.le_of_lt h₉)
  rw [Nat.mul_assoc] at h₁₀
  have h₁₁ := Nat.mul_le_mul_right (s*x) h₆
  have h₁₂ := Nat.mul_le_mul (by omega : q≤u) (by omega : r≤u)
  have h₁₃ := Nat.mul_le_mul_right x (by omega : 36*(q*r)≤s)
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₁₃
  have h₁₄ := Nat.mul_le_mul_right (r*(s*x)) h₆
  obtain ⟨i,hi'⟩ := high_exists (by omega : 1<j+2)
  have h₁₅ := hi'.bound
  have h₁₆ : OffFivePlan 17 0 3 := ⟨.inl rfl,by decide,by decide,by omega,by omega⟩
  have h₁₇ := f.before.off_five_square (by decide) h₁₆ (by omega : 10000≤r*(s*x))
    (by omega) hn f.last f.plast f.top f.endpoint
  have h₁₈ := mixed_price (q_pos (by decide) (by omega)) h₁₇ f.price
  have := Nat.le_mul_of_pos_left (r*x) (by omega : 0<q)
  have := Nat.le_mul_of_pos_right r hx
  exact Nat.not_le_of_lt (hj _ _ (by omega) hi') (f.before.off_seventeen_small_cost
    (by omega) hi'.large h₁₃ (by omega) h₁₁ h₁₀ (by omega)
    f.first f.small f.psmall f.mid f.last f.plast h₁₈)

theorem AboveTwo.four_list_seventeen (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s x, OddBand n b (17*(q*(r*(s*x)))) →
      IsPrime q → IsPrime r → IsPrime s → 17<q → q<r → r<s → FourSupport 17 q r s x →
      a (17*(q*(r*(s*x))))≤c*modulus (17*(q*(r*(s*x)))) → 17*(q*(r*(s*x)))<w :=
  hg.fb_scaled_bound seventeenPrime (by decide) b c (hg.off_seventeen_last (b+c))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.off_seventeen_last
#print axioms A211384Rounding.AboveTwo.four_list_seventeen
