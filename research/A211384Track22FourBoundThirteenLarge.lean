import A211384Track22FourBoundThirteenLast

/-!
# A bound for the ratio of the two largest primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_thirteen_large (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      13<q → q<r → r<s → 2*(13*(q*(r*s)))<n →
      Q 2 (13*(q*(r*s)))≤b → a (13*(q*(r*s)))≤c*modulus (13*(q*(r*s))) → q<w ∨ s<26*r := by
  obtain ⟨v,hv⟩ := hg.fo_separate (b+c) 10
  obtain ⟨t,ht⟩ := hg.triples.isolated (b+c)
  refine ⟨v+t+10000,?_⟩
  intro n q r s h hq hr hs hh hi hj hn hc hm
  by_cases hw : q<v+t+10000
  · exact .inl hw
  right
  apply Nat.lt_of_not_ge
  intro hs'
  have hk := h.fo_grid thirteenPrime hq hr hs (by decide) (by omega) hi hj hn
    (by omega : Q 2 (13*(q*(r*s)))≤b+c)
  have h₁ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₂ := Nat.mul_le_mul_left q (by omega : r+1≤s)
  rw [Nat.mul_add,Nat.mul_one] at h₂
  have h₃ := Nat.mul_le_mul_right s (by omega : q+1≤r)
  rw [Nat.add_mul,Nat.one_mul] at h₃
  have h₄ : 26*(r*s)≤q*(r*s) := by
    apply Nat.le_of_not_lt
    intro he'
    have hL := Nat.le_mul_of_pos_left s (by omega : 0<r)
    have hN := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
    have ht' := Nat.mul_le_mul_right (r*s) (by omega : 13+1≤q)
    rw [Nat.add_mul,Nat.one_mul] at ht'
    exact ht n (13*(r*s)) (q*(r*s)) h (by omega) (by omega) (by omega) (by omega)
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
  have h₉ := four_upper thirteenPrime hq hr hs (Nat.le_trans hm
    (Nat.mul_le_mul_right _ (by omega : c≤b+c)))
  have he₁ := Nat.mul_le_mul_left q hs'
  rw [Nat.mul_left_comm] at he₁
  have he₂ := Nat.mul_le_mul_right (r*s) (by omega : 10000≤q)
  have he₃ := h.fb_thirteen_triple (by omega : 1000≤q*r) he₁ (by omega : 2*(q*s)+10≤r*s)
    he₂ (by omega) hk.five hk.six hk.seven hk.eight hk.ten hk.last
  have he₄ := fb_cancel (q_pos (by decide : 0<13) (by omega : 0<r*s))
    (q_pos (by decide) (by omega)) he₃ h₉
  exact Nat.not_le_of_lt (hv n 13 (q*s) (r*s) h thirteenPrime (by decide) (by omega)
    (by omega) (by omega) (by omega) hk.six hk.seven hk.eight) he₄

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_thirteen_large
