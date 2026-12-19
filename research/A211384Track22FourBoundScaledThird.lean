import A211384Track22FourBoundScaledRatio

/-!
# Bounding the third prime with repetitions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_scaled_third (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 13 q r s x → r<w := by
  obtain ⟨v,hv⟩ := hg.fo_separate b 10
  obtain ⟨w,hw⟩ := hg.fb_ordered b (1000+v)
  obtain ⟨u,hu⟩ := hg.fb_scaled_ratio b
  obtain ⟨t,ht⟩ := hg.fb_thirteen_spacing b
  refine ⟨w+u+26*(10000+t),?_⟩
  intro n q r s x g
  apply Nat.lt_of_not_ge
  intro hr
  have hi := g.hj
  have hj := g.hk
  have hq := hu n q r s x g (by omega)
  have f := hw _ _ _ _ _ _ g (by omega)
  have h₁ := f.lim
  have h₂ := f.left
  have h₃ := f.right
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 10000≤q)
  have hn := f.below
  have ha : Q 13 (r*(s*x))*Q 13 (q*(r*x))*Q 13 (r*(s*x))≤
      b^9*Q 13 (q*(r*(s*x))) := by
    by_cases hh : 26*r≤s
    · have h₅ := Nat.mul_le_mul_right x (Nat.mul_le_mul_left q hh)
      rw [Nat.mul_left_comm q 26,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at h₅
      exact f.before.fb_thirteen_triple (by omega : 1000≤q*(r*x)) h₅ h₃ h₄
        (by omega) f.first f.mid f.last f.plast f.top f.endpoint
    obtain ⟨he₀,he₁,he₂⟩ := ht n q r s f.before f.hq f.hr f.hs (by omega)
      hi hj f.grid.below f.grid.last hq (by omega)
    have he₃ := Nat.le_mul_of_pos_right s f.hx
    have he₄ := Nat.mul_le_mul_right (s*x) (by omega : 4*q+1≤r)
    have he₅ := Nat.mul_le_mul_right (s*x) (by omega : 2*r+1≤13*q)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at he₄
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at he₅
    have he₆ := Nat.mul_le_mul_right x (Nat.mul_le_mul_left r he₀)
    rw [Nat.mul_left_comm r 26,Nat.mul_comm r q] at he₆
    simp only [Nat.mul_assoc] at he₆
    exact f.before.fb_thirteen_comparable (by omega : 1000≤q*(r*x)) (by omega : 1000≤q*(s*x))
      (by omega) (by omega) he₆ h₄ (by omega) f.first f.pmid f.last f.plast f.top f.endpoint
  have he := fb_cancel (q_pos (by decide) (by omega)) (q_pos (by decide) (by omega)) ha f.price
  exact Nat.not_le_of_lt (hv n 13 _ _ f.before thirteenPrime (by decide) (by omega)
    (by omega) (by omega : 2*(q*(s*x))+3≤r*(s*x)) (by omega) f.mid f.last f.plast) he

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_scaled_third
