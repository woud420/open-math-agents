import A211384Track22FourBoundSevenSmallCost

/-!
# Large middle ratios when seven is least
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_scaled_seven_ratio (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 7 q r s x → w≤r → r<14*q := by
  obtain ⟨v,hv⟩ := hg.fo_separate b 9
  obtain ⟨w,hw⟩ := hg.fb_ordered b (1000+v)
  refine ⟨w,?_⟩
  intro n q r s x g hr
  apply Nat.lt_of_not_ge
  intro hh
  have f := hw _ _ _ _ _ _ g hr
  have h₁ := f.lim
  have h₂ := f.left
  have h₃ := f.right
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (by have := f.final;omega : 14≤q)
  have hn := f.below
  have h₅ := f.before.fb_square (by omega : 1000≤r*(s*x)) h₄
    (by omega) f.last f.top f.endpoint
  have h₆ := Nat.mul_le_mul_right (s*x) hh
  rw [Nat.mul_assoc] at h₆
  have h₇ := f.before.fb_square (by omega : 1000≤q*(s*x)) h₆
    (by omega) f.mid f.last f.plast
  have h₈ := fb_second (q_pos (by decide) (by omega))
    (q_pos (by decide) (by omega)) h₅ h₇ f.price
  exact Nat.not_le_of_lt (hv n 7 _ _ f.before sevenPrime (by decide) (by omega)
    (by omega) h₂ (by omega) f.first f.mid f.pmid) h₈

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_scaled_seven_ratio
