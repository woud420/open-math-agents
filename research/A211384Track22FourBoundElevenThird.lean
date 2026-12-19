import A211384Track22FourBoundElevenSpace

/-!
# The third prime with least factor eleven is bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_eleven_second (hz : 0<z) (hy : 0<y) (ha : z^2≤b^5*t) (hb : y^2≤b^5*z)
    (hm : t≤b*(z*(y*x))) : y≤b^11*x := by
  rw [Nat.pow_two] at ha hb
  rw [Nat.mul_comm z (y*x)] at hm
  have hh := square_cancel hz ha hm
  rw [←Nat.pow_succ,Nat.mul_comm y x] at hh
  have he := square_cancel hy hb hh
  rw [←Nat.pow_add] at he
  exact he


theorem AboveTwo.fb_eleven_third (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      11<q → q<r → r<s → 2*(11*(q*(r*s)))<n →
      Q 2 (11*(q*(r*s)))≤b → a (11*(q*(r*s)))≤c*modulus (11*(q*(r*s))) → r<w := by
  obtain ⟨u,hu⟩ := hg.fb_eleven_space (b+c)
  obtain ⟨v,hv⟩ := hg.fo_separate (b+c) 11
  obtain ⟨t,ht⟩ := hg.triples.isolated (b+c)
  refine ⟨22*u+v+t+1000,?_⟩
  intro n q r s h hq hr hs hh hi hj hn hc hm
  apply Nat.lt_of_not_ge
  intro hw
  have hk := h.fo_grid elevenPrime hq hr hs (by decide) hh hi hj hn
    (by omega : Q 2 (11*(q*(r*s)))≤b+c)
  have h₁ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₂ := Nat.mul_le_mul_left q (by omega : r+1≤s)
  rw [Nat.mul_add,Nat.mul_one] at h₂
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
  have h₉ := four_upper elevenPrime hq hr hs (Nat.le_trans hm
    (Nat.mul_le_mul_right _ (by omega : c≤b+c)))
  have he₁ : 22*(q*s)≤r*s := by
    by_cases ha : u≤q
    · exact hu n q r s h hq hr hs hh hi hj ha (by omega) hk.six hk.seven hk.nine hk.eight
    have := Nat.mul_le_mul_right s (by omega : 22*q≤r)
    rwa [Nat.mul_assoc] at this
  have he₂ := h.fb_eleven_square (by omega : 1000≤q*s) he₁ (by omega) hk.six hk.seven hk.eight
  have he₃ := h.fb_eleven_square (by omega : 1000≤r*s) h₄ (by omega) hk.seven hk.ten hk.last
  have he₄ := fb_eleven_second (q_pos (by decide : 0<11) (by omega : 0<r*s))
    (q_pos (by decide) (by omega)) he₃ he₂ h₉
  exact Nat.not_le_of_lt (hv n 11 (q*r) (q*s) h elevenPrime (by decide) (by omega)
    (by omega) (by omega) (by omega) hk.five hk.six hk.nine) he₄

end A211384Rounding
#print axioms A211384Rounding.fb_eleven_second
#print axioms A211384Rounding.AboveTwo.fb_eleven_third
