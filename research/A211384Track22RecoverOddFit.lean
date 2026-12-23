import A211384Track22RecoverInitial
import A211384Track22FiniteGreedyOriginThirteenChain
import A211384Track22GridLaneSmall

/-!
# Fitting two product comparisons below half an odd triple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def FitPair (p s r : ℕ) : Prop :=
  ∃ u v m, 0 < u ∧ 0 < v ∧ (¬2 ∣ u ∨ ¬2 ∣ v) ∧ 0 < m ∧
    2*m ≤ p ∧ p*s ≤ u*(m*r) ∧ p ≤ v*m ∧ 2*(u*(v*m)) ≤ p*s

theorem fit_long (hp : 3 ≤ p) (hs : 9 ≤ s) (hr : s ≤ r) :
    FitPair p s r := by
  refine ⟨3,3,p/2,by decide,by decide,.inl (by decide),by omega,by omega,?_,by omega,?_⟩
  · rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) hr
  have := Nat.mul_le_mul_left p hs
  omega

theorem fit_short (hp : 3 ≤ p) (hl : p*s ≤ 2*(p/2*r))
    (hh : 12*(p/2) ≤ p*s) : FitPair p s r :=
  ⟨2,3,p/2,by decide,by decide,.inr (by decide),by omega,by omega,hl,by omega,by omega⟩

theorem fit_odd (hp : IsPrime p) (hs : IsPrime s) (hr : IsPrime r)
    (hu : 2 < p) (hf : p < s) (hg : s < r) :
    FitPair p s r ∨ p=3 ∧ s=5 ∧ r=7 := by
  by_cases ha : 9 ≤ s
  · exact .inl (fit_long hu ha hg.le)
  have h₁ := odd_prime_not_even hp hu
  have h₂ := lane_small_prime hs (by omega)
  have h₃ := lane_small_prime hr (by omega)
  rcases (show p=3 ∧ s=5 ∨ p=3 ∧ s=7 ∨ p=5 ∧ s=7 by omega)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases hh : r=7
    · exact .inr ⟨rfl,rfl,hh⟩
    exact .inl (fit_short (by decide) (by norm_num;omega) (by decide))
  · exact .inl (fit_short (by decide) (by norm_num;omega) (by decide))
  exact .inl (fit_short (by decide) (by norm_num;omega) (by decide))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.fit_long
#print axioms A211384Rounding.LastFall.fit_short
#print axioms A211384Rounding.LastFall.fit_odd
