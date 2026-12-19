import A211384Track22FourBoundScaledSevenRatio

/-!
# The third prime with least factor seven and arbitrary multiplicities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

set_option maxRecDepth 3000

theorem AboveTwo.fb_scaled_seven_third (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b 7 q r s x → r<w := by
  obtain ⟨u,hu⟩ := hg.fb_space b
  obtain ⟨v,hv⟩ := hg.fb_cases b
  obtain ⟨t,ht⟩ := hg.fb_scaled_seven_ratio b
  obtain ⟨w,hw⟩ := hg.fb_ordered b (u+v+1000)
  refine ⟨t+w+14*(u+1000),?_⟩
  intro n q r s x g
  apply Nat.lt_of_not_ge
  intro hr
  have hq := ht n q r s x g (by omega)
  have f := hw _ _ _ _ _ _ g (by omega)
  have h := g.before
  have h₁ := f.lim
  have h₂ := f.left
  have h₃ := f.right
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 1000≤q)
  have hn := f.below
  obtain ⟨ha,hb⟩ := hv n _ _ _ _ h (by omega) h₂
    (by omega : 2*(q*(s*x))+3≤r*(s*x)) h₄ (by omega) f.first f.mid f.last f.pmid
    f.plast f.top f.endpoint f.price
  rw [←Nat.mul_assoc q,←Nat.mul_assoc q,←Nat.mul_assoc 14] at ha
  rw [←Nat.mul_assoc r,←Nat.mul_assoc q,←Nat.mul_assoc 14] at hb
  have he := Nat.lt_of_mul_lt_mul_right ha
  have hf := Nat.lt_of_mul_lt_mul_right hb
  have hh := g.hi
  have hi := g.hj
  have hj := g.hk
  have hx := Nat.le_mul_of_pos_right q (by omega : 0<r)
  have hy := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
  have hn' := g.grid.below
  have ho : ¬2∣7*(q*(r*s)) := by
    intro hd
    have := fix_three_dvd g.hq g.hr g.hs twoPrime
      ((twoPrime.coprime_of_not_dvd (by decide : ¬2∣7)).dvd_of_dvd_mul_left hd)
    omega
  have hc := Nat.le_trans (h.odd_divisor (by omega : 1<7*(q*r)) ho
    ⟨s,by ac_rfl⟩ hn') g.grid.last
  have h₅ := Nat.lt_of_mul_lt_mul_right (by
    simpa only [Nat.mul_assoc] using (by omega : 2*(q*(r*x))<q*(s*x)) :
      (2*(q*r))*x<(q*s)*x)
  have h₆ := Nat.lt_of_mul_lt_mul_right (by
    simpa only [Nat.mul_assoc] using (by omega : 2*(q*(s*x))<r*(s*x)) :
      (2*(q*s))*x<(r*s)*x)
  rw [Nat.mul_left_comm 2 q] at h₅
  rw [←Nat.mul_assoc] at h₆
  have h₇ := Nat.mul_le_mul_left q (Nat.lt_of_mul_lt_mul_left h₅ : 2*r+1≤s)
  have h₈ := Nat.mul_le_mul_right s (Nat.lt_of_mul_lt_mul_right h₆ : 2*q+1≤r)
  rw [Nat.mul_succ,Nat.mul_left_comm q 2] at h₇
  rw [Nat.succ_mul,Nat.mul_assoc] at h₈
  exact hu n q r s h g.hq g.hr g.hs hh hi hj (by omega) (by omega)
    (by omega) (by omega) g.grid.six g.grid.seven hc g.grid.nine he hf

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_scaled_seven_third
