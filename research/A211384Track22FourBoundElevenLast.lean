import A211384Track22FourBoundElevenThird

/-!
# The largest prime with least factor eleven is bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_eleven_last (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      11<q → q<r → r<s → 2*(11*(q*(r*s)))<n →
      Q 2 (11*(q*(r*s)))≤b → a (11*(q*(r*s)))≤c*modulus (11*(q*(r*s))) → s<w := by
  obtain ⟨u,hu⟩ := hg.fb_eleven_third b c
  let D := a (11*(u*u))
  let B := b+c+D
  obtain ⟨v,hv⟩ := hg.fo_separate B 7
  obtain ⟨t,ht⟩ := hg.triples.isolated B
  refine ⟨22*u+v+t+1000,?_⟩
  intro n q r s h hq hr hs hh hi hj hn hc hm
  apply Nat.lt_of_not_ge
  intro hw
  have hB : b+c≤B := Nat.le_add_right ..
  have hk := h.fo_grid elevenPrime hq hr hs (by decide) hh hi hj hn
    (by omega : Q 2 (11*(q*(r*s)))≤B)
  have hl := hu n q r s h hq hr hs hh hi hj hn hc hm
  have h₁ := Nat.le_mul_of_pos_left s (by omega : 0<q)
  have h₃ := Nat.mul_le_mul_right s (by omega : q+1≤r)
  rw [Nat.add_mul,Nat.one_mul] at h₃
  have h₄ : 22*(r*s)≤q*(r*s) := by
    apply Nat.le_of_not_lt
    intro he'
    have hL := Nat.le_mul_of_pos_left s (by omega : 0<r)
    have hN := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
    have ht' := Nat.mul_le_mul_right (r*s) (by omega : 11+1≤q)
    rw [Nat.add_mul,Nat.one_mul] at ht'
    exact ht n (11*(r*s)) (q*(r*s)) h (by omega) (by omega) (by omega) (by omega)
      hk.eight hk.ten
  have h₆ : 2*(q*s)<r*s := Nat.lt_of_not_ge fun he =>
    ht n _ _ h (by omega) (by omega) he (by omega) hk.six hk.seven
  rw [←Nat.mul_assoc] at h₆
  have h₈ := Nat.mul_le_mul_right s (Nat.lt_of_mul_lt_mul_right h₆ : 2*q+1≤r)
  rw [Nat.succ_mul,Nat.mul_assoc] at h₈
  have h₉ := four_upper elevenPrime hq hr hs (Nat.le_trans hm
    (Nat.mul_le_mul_right _ (by omega : c≤B)))
  have he₃ := h.fb_eleven_square (by omega : 1000≤r*s) h₄ (by omega) hk.seven hk.ten hk.last
  rw [Nat.pow_two] at he₃
  rw [Nat.mul_comm (Q 11 (r*s))] at h₉
  have he₄ := square_cancel (q_pos (by decide : 0<11) (by omega : 0<r*s)) he₃ h₉
  have he₅ : Q 11 (q*r)≤B := Nat.le_trans (bounded_transfer
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<r))
    (Nat.mul_le_mul (by omega : q≤u) (by omega : r≤u))) (Nat.le_add_left ..)
  rw [←Nat.pow_succ,Nat.mul_comm (Q 11 (q*s))] at he₄
  apply Nat.not_le_of_lt (hv n 11 (q*s) (r*s) h elevenPrime (by decide) (by omega)
    (by omega) (by omega) (by omega) hk.six hk.seven hk.eight)
  rw [Nat.pow_succ B 6,Nat.mul_assoc]
  exact Nat.le_trans he₄ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he₅))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_eleven_last
