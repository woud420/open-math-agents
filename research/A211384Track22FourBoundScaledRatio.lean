import A211384Track22FourBoundScaledOrder

/-!
# Thirteen bounds the middle ratio even for repeated prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem FbOrdered.thirteen_small (f : FbOrdered n b 13 q r s x t) (ht : 1000≤t) :
    Q 13 (r*(s*x))≤b^6*(Q 13 (q*(r*x))*Q 13 (q*(s*x))) := by
  have h₁ := f.lim
  have h₂ := f.left
  have h₃ := f.right
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (by have := f.final;omega : 26≤q)
  have h₅ := f.before.fb_thirteen_full (by omega : 1000≤r*(s*x)) h₄
    (by have := f.below;omega) f.last f.top f.endpoint
  exact fb_small_six (q_pos (by decide) (by omega)) h₅ f.price

theorem AboveTwo.fb_scaled_ratio (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 13 q r s x → w≤r → r<26*q := by
  obtain ⟨v,hv⟩ := hg.fo_separate b 11
  obtain ⟨w,hw⟩ := hg.fb_ordered b (1000+v)
  refine ⟨w,?_⟩
  intro n q r s x g hr
  apply Nat.lt_of_not_ge
  intro hh
  have f := hw _ _ _ _ _ _ g hr
  have h₁ := f.lim
  have h₂ := f.left
  have h₃ := f.right
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (by have := f.final;omega : 26≤q)
  have hn := f.below
  have h₅ := f.before.fb_thirteen_full (by omega : 1000≤r*(s*x)) h₄
    (by omega) f.last f.top f.endpoint
  have h₆ := Nat.mul_le_mul_right (s*x) hh
  rw [Nat.mul_assoc] at h₆
  have h₇ := f.before.fb_thirteen_full (by omega : 1000≤q*(s*x)) h₆
    (by omega) f.mid f.last f.plast
  have h₈ := fb_eleven_second (q_pos (by decide) (by omega))
    (q_pos (by decide) (by omega)) h₅ h₇ f.price
  exact Nat.not_le_of_lt (hv n 13 _ _ f.before thirteenPrime (by decide) (by omega)
    (by omega) h₂ (by omega) f.first f.mid f.pmid) h₈

end A211384Rounding
#print axioms A211384Rounding.FbOrdered.thirteen_small
#print axioms A211384Rounding.AboveTwo.fb_scaled_ratio
