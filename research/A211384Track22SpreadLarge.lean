import A211384Track22SpreadLayout
import A211384Track22OffsetLSevTotal

/-!
# Changing the size thresholds in the least prime argument
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A F R S H s : Nat} {l : List Nat}

theorem spread_spare (hy : ¬FourOrLess (p*A)) (hp : IsPrime p) :
    ∀ i j k, ∃ s, Factor A s ∧ s≠p ∧ s≠i ∧ s≠j ∧ s≠k := by
  intro i j k
  apply Classical.byContradiction
  intro hn
  apply hy
  refine ⟨p,i,j,k,?_⟩
  intro s hs hd
  by_cases hm : s=p ∨ s=i ∨ s=j ∨ s=k
  · exact hm
  have hv := factor_of_other (show Factor (p*A) s from ⟨hs,hd⟩) rfl hp (by omega)
  exact False.elim (hn ⟨s,⟨hs,hv⟩,by omega,by omega,by omega,by omega⟩)

theorem AboveTwo.spread_split (hg : AboveTwo) (b c t : Nat) :
    ∃ u K, ∀ n p A, OddBand n b (p*A) → IsPrime p →
      (∀ q, Factor (p*A) q → p≤q) → a (p*A)≤c*modulus (p*A) →
      u≤p*A → (p*A)%3=1 →
      (∀ d, d∣p*A → t≤d → d<p*A → d%3=1 → Q 2 (d-1)≤b) →
      p.log2<100000000000 ∨ FourOrLess (p*A) ∨ ∃ r z, IsPrime r ∧ p*A=r*z ∧ z≤K := by
  obtain ⟨i,hi⟩ := hg.triples.isolated b
  obtain ⟨j,hj⟩ := hg.mixed_spread b
  obtain ⟨k,hk⟩ := hg.large_no_reset b c
  obtain ⟨m,hm⟩ := hg.spread_least b c
  let w := i+t+100
  refine ⟨j+m,24*w*w*k,?_⟩
  intro n p A h hp hl ha hy he hb
  by_cases hs : FourOrLess (p*A)
  · exact .inr (.inl hs)
  by_cases hd : ∃ r z, IsPrime r ∧ p*A=r*z ∧ z≤24*w*w*k
  · exact .inr (.inr hd)
  by_cases hh : p<17
  · exact .inl (Nat.lt_of_le_of_lt (Nat.log2_le_self _) (by omega))
  have ht : p≤k := Nat.le_of_not_gt fun h₁=>Nat.not_lt_of_ge ha
    (hk _ _ h (fun r hr=>Nat.le_trans (Nat.le_of_lt h₁) (hl r hr)))
  refine .inl (hm n p A w ⟨⟨h,by unfold w;omega,he,hj _ _ h (by omega),?_,?_,?_,?_⟩,
    hp,hl,spread_spare hs hp⟩ ha (by omega))
  · intro x z hx
    exact hi n x z h.before (by unfold w at hx;omega)
  · intro d h₁ h₂
    exact hb d h₁ (by unfold w at h₂;omega)
  · exact fun r hr=>Nat.le_trans (by omega) (hl r hr)
  intro r z hr hz
  exact Nat.le_trans (Nat.mul_le_mul_left _ ht)
    (Nat.le_of_not_gt fun h₂=>hd ⟨r,z,hr,hz,Nat.le_of_lt h₂⟩)

end A211384Rounding
#print axioms A211384Rounding.spread_spare
#print axioms A211384Rounding.AboveTwo.spread_split
