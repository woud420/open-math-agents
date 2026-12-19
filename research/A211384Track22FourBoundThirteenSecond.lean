import A211384Track22FourBoundThirteenSpacing

/-!
# A bounded second prime when thirteen is the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_thirteen_second (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      13<q → q<r → r<s → 2*(13*(q*(r*s)))<n →
      Q 2 (13*(q*(r*s)))≤b → a (13*(q*(r*s)))≤c*modulus (13*(q*(r*s))) → q<w := by
  obtain ⟨v,hv⟩ := hg.fo_separate (b+c) 10
  obtain ⟨u,hu⟩ := hg.fb_thirteen_large b c
  obtain ⟨w,hw⟩ := hg.fb_thirteen_ratio b c
  obtain ⟨t,ht⟩ := hg.fb_thirteen_spacing (b+c)
  refine ⟨v+u+w+t+10000,?_⟩
  intro n q r s h hq hr hs hh hi hj hn hc hm
  apply Nat.lt_of_not_ge
  intro hq'
  have hs' := hu n q r s h hq hr hs hh hi hj hn hc hm
  have hr' := hw n q r s h hq hr hs hh hi hj hn hc hm
  obtain ⟨h₀,h₀',h₀''⟩ := ht n q r s h hq hr hs (by omega) hi hj hn
    (by omega) (by omega) (by omega)
  have hk := h.fo_grid thirteenPrime hq hr hs (by decide) (by omega) hi hj hn
    (by omega : Q 2 (13*(q*(r*s)))≤b+c)
  have h₁ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₂ := Nat.mul_le_mul_left q (by omega : r+1≤s)
  rw [Nat.mul_add,Nat.mul_one] at h₂
  have h₃ := Nat.mul_le_mul_right s (by omega : q+1≤r)
  rw [Nat.add_mul,Nat.one_mul] at h₃
  have h₆ := Nat.mul_le_mul_right s (by omega : 4*q+1≤r)
  have h₇ := Nat.mul_le_mul_right s (by omega : 2*r+1≤13*q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₆
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at h₇
  have h₉ := four_upper thirteenPrime hq hr hs (Nat.le_trans hm
    (Nat.mul_le_mul_right _ (by omega : c≤b+c)))
  have he₁ := Nat.mul_le_mul_left r h₀
  rw [Nat.mul_left_comm r 26,Nat.mul_comm r q] at he₁
  have he₂ := Nat.mul_le_mul_right (r*s) (by omega : 10000≤q)
  have he₃ := h.fb_thirteen_comparable (by omega : 1000≤q*r) (by omega : 1000≤q*s)
    (by omega : 4*(q*s)+1000≤r*s) (by omega : 2*(r*s)+1000≤13*(q*s))
    he₁ he₂ (by omega) hk.five hk.nine hk.seven hk.eight hk.ten hk.last
  have he₄ := fb_cancel (q_pos (by decide : 0<13) (by omega : 0<r*s))
    (q_pos (by decide) (by omega)) he₃ h₉
  exact Nat.not_le_of_lt (hv n 13 (q*s) (r*s) h thirteenPrime (by decide) (by omega)
    (by omega) (by omega) (by omega) hk.six hk.seven hk.eight) he₄

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_thirteen_second
