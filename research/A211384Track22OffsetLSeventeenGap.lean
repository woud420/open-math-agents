import A211384Track22MixedThird

/-!
# Prime ratios above six when the least prime is seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.off_seventeen_gap (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime r → IsPrime s →
      17<q → q<r → 20≤s → w≤q*s → 34*(r*s)<n →
      Q 2 (q*s)≤b → Q 2 (r*s)≤b → Q 2 (17*(q*s))≤b →
      Q 2 (17*(r*s))≤b → 6*q<r := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.low_previous b
  obtain ⟨l,hl⟩ := hg.odd_pqr_predecessor b
  refine ⟨2*(u+v+l+100),?_⟩
  intro n q r s h hr hs hh hi hj hw hn hf he hy hz
  apply Nat.lt_of_not_ge
  intro h₂
  have h₀ := Nat.mul_le_mul_right s (Nat.le_of_lt hi)
  have h₉ := hv n _ h (by omega) (by omega) he (no_three_pair hr hs)
  have h₁₀ := Nat.le_trans (hl n _ _ _ h seventeenPrime hr hs (by decide)
    (by omega) (by omega) (by omega) (by omega) hz) hz
  have ho : ¬3∣s*r := by
    intro hd
    have := prime_two_factors threePrime hs hr hd
    omega
  rw [Nat.mul_comm q s] at hf hy hw
  rw [Nat.mul_comm r s] at he hz hn h₉ h₁₀ h₀
  rw [Nat.mul_comm q s] at h₀
  have sep : ∀ i j, u+100≤i → i+4≤j → j≤2*i → 2*j<n →
      Q 2 i≤b → Q 2 j≤b → False := fun i j ht => hu _ i j h (by omega)
  by_cases hm : 3∣s*r-1
  · exact mixed_gap (by omega) sep hj (by omega) (by omega) hr hi h₂ he
      (by omega) hf hm (h.low_div hm (by decide) (by omega) (by omega) h₉)
  have hm' : 3∣17*(s*r)-1 := by
    have : s*r%3=2 := by omega
    exact ⟨17*(s*r/3)+11,by omega⟩
  have hp := h.low_div hm' (by decide) (by omega) (by omega) h₁₀
  rw [←Nat.mul_assoc] at hz hy hm' hp
  exact mixed_gap (by omega) sep (by omega : 20≤17*s) (by omega)
    (by rw [Nat.mul_assoc];omega) hr hi h₂ hz
    (by rw [Nat.mul_assoc];omega) hy hm' hp

theorem AboveTwo.off_seventeen_gaps (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      17<q → q<r → r<s → 20≤q → w≤q →
      FoGrid n b 17 q r s → 6*q<r ∧ 6*r<s := by
  obtain ⟨w,hw⟩ := hg.off_seventeen_gap b
  refine ⟨w,?_⟩
  intro n q r s h hq hr hs hi hj hk hh hl g
  have h₀ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
  have h₁ := Nat.le_mul_of_pos_right q (by omega : 0<s)
  have h₂ := Nat.le_mul_of_pos_right r (by omega : 0<q)
  have h₃ := Nat.mul_le_mul_left q (show s≤r*s from Nat.le_mul_of_pos_left _
    (by omega))
  have hn := g.below
  have h₄ := hw n q r s h hr hs hi hj (by omega) (by omega) (by omega)
    g.six g.seven g.nine g.eight
  have h₅ := g.six
  have h₆ := g.nine
  have h₇ := g.five
  rw [Nat.mul_comm q s] at h₅ h₆ h₃
  rw [Nat.mul_comm q r] at h₇
  have h₈ : Q 2 (17*(r*q))≤b := by
    have ha := h.scale twoPrime (by omega : 1<17*(r*q)) (by omega : 0<s)
      (.inr (odd_prime_not_even hs (by omega)))
      (by rw [show s*(17*(r*q))=17*(q*(r*s)) by ac_rfl];exact hn)
    rw [show s*(17*(r*q))=17*(q*(r*s)) by ac_rfl] at ha
    exact Nat.le_trans ha g.last
  exact ⟨h₄,hw n r s q h hs hq (by omega) hk hh (by omega) (by omega)
    h₇ h₅ h₈ h₆⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.off_seventeen_gap
#print axioms A211384Rounding.AboveTwo.off_seventeen_gaps
