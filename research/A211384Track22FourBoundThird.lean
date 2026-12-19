import A211384Track22FourBoundSeven

/-!
# The third prime with least factor seven is bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_seven_third (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      7<q → q<r → r<s → 2*(7*(q*(r*s)))<n →
      Q 2 (7*(q*(r*s)))≤b → a (7*(q*(r*s)))≤c*modulus (7*(q*(r*s))) → r<w := by
  obtain ⟨u,hu⟩ := hg.fb_seven b c
  obtain ⟨v,hv⟩ := hg.fo_separate (b+c) 9
  obtain ⟨t,ht⟩ := hg.triples.isolated (b+c)
  refine ⟨14*u+v+t+1000,?_⟩
  intro n q r s h hq hr hs hh hi hj hn hc hm
  apply Nat.lt_of_not_ge
  intro hw
  have hk := h.fo_grid sevenPrime hq hr hs (by decide) hh hi hj hn
    (by omega : Q 2 (7*(q*(r*s)))≤b+c)
  have hl := hu n q r s h hq hr hs hh hi hj hn hc hm
  have h₁ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₂ := Nat.mul_le_mul_left q (by omega : r+1≤s)
  rw [Nat.mul_add,Nat.mul_one] at h₂
  have h₃ := Nat.mul_le_mul_right s (by omega : q+1≤r)
  rw [Nat.add_mul,Nat.one_mul] at h₃
  have h₄ : 14*(r*s)≤q*(r*s) := by
    apply Nat.le_of_not_lt
    intro he'
    have hL := Nat.le_mul_of_pos_left s (by omega : 0<r)
    have hN := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
    have ht' := Nat.mul_le_mul_right (r*s) (by omega : 7+1≤q)
    rw [Nat.add_mul,Nat.one_mul] at ht'
    exact ht n (7*(r*s)) (q*(r*s)) h (by omega) (by omega) (by omega) (by omega)
      hk.eight hk.ten
  have h₅ : 2*(q*r)<q*s := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) hk.five hk.six
  have h₆ : 2*(q*s)<r*s := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) hk.six hk.seven
  rw [Nat.mul_left_comm 2 q] at h₅
  rw [←Nat.mul_assoc] at h₆
  have h₇ := Nat.mul_le_mul_left q (Nat.lt_of_mul_lt_mul_left h₅ : 2*r+1≤s)
  have h₈ := Nat.mul_le_mul_right s (Nat.lt_of_mul_lt_mul_right h₆ : 2*q+1≤r)
  rw [Nat.mul_succ,Nat.mul_left_comm q 2] at h₇
  rw [Nat.succ_mul,Nat.mul_assoc] at h₈
  have h₉ := four_upper sevenPrime hq hr hs (Nat.le_trans hm
    (Nat.mul_le_mul_right _ (by omega : c≤b+c)))
  have he₁ := Nat.mul_le_mul_right s (by omega : 14*q≤r)
  rw [Nat.mul_assoc] at he₁
  have he₂ := h.fb_square (by omega : 1000≤q*s) he₁ (by omega) hk.six hk.seven hk.eight
  have he₃ := h.fb_square (by omega : 1000≤r*s) h₄ (by omega) hk.seven hk.ten hk.last
  have he₄ := fb_second (q_pos (by decide : 0<7) (by omega : 0<r*s))
    (q_pos (by decide) (by omega)) he₃ he₂ h₉
  exact Nat.not_le_of_lt (hv n 7 (q*r) (q*s) h sevenPrime (by decide) (by omega)
    (by omega) (by omega) (by omega) hk.five hk.six hk.nine) he₄

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_seven_third
