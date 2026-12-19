import A211384Track22MixedNarrow

/-!
# Uniform separation for bounded residual factor and least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.mixed_scaled (hg : AboveTwo) (hp : IsPrime p) (hi : 17≤p) (b l : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b p q r s x → x≤l → w≤s →
      l≤q ∧ 2*p<q ∧ 2*q<r ∧ 2*r<p*q ∧ 2*r<s := by
  obtain ⟨v,hv⟩ := hg.mixed_narrow hp hi b
  obtain ⟨w,hw⟩ := hg.mixed_largest hp hi b ((v+p*l)*l)
  refine ⟨w,?_⟩
  intro n q r s x f hx hs
  have hr : v+p*l<r := Nat.lt_of_not_ge fun he =>
    Nat.not_lt_of_ge hs (hw _ _ _ _ _ f (Nat.mul_le_mul he hx))
  have h := hv _ _ _ _ _ f (by omega)
  have := h.2.2.1
  exact ⟨Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (show p*l<p*q by omega)),h⟩

theorem AboveTwo.mixed_uniform (hg : AboveTwo) (b k l : Nat) :
    ∃ w, ∀ n p q r s x, FbScaled n b p q r s x → 17≤p → p≤k → x≤l → w≤s →
      l≤q ∧ 2*p<q ∧ 2*q<r ∧ 2*r<p*q ∧ 2*r<s := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ hi hj => by omega⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases he : IsPrime (k+1) ∧ 17≤k+1
    · obtain ⟨w,hw⟩ := hg.mixed_scaled he.1 he.2 b l
      refine ⟨w+v,?_⟩
      intro n p q r s x f hi hj hx hs
      by_cases hc : p=k+1
      · subst p
        exact hw _ _ _ _ _ f hx (by omega)
      exact hv _ _ _ _ _ _ f hi (by omega) hx (by omega)
    refine ⟨v,?_⟩
    intro n p q r s x f hi hj hx hs
    have : p≠k+1 := fun e => he (e ▸ And.intro f.hp hi)
    exact hv _ _ _ _ _ _ f hi (by omega) hx hs

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mixed_scaled
#print axioms A211384Rounding.AboveTwo.mixed_uniform
