import A211384TriSixthPrime

/-!
# Constant fourth quotient at the prime sixth
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 800000
set_option maxRecDepth 48000

variable {m s q r : ℕ}

theorem sixth_four (hm : 13 ≤ m) (hu : Bad (2*(2*m))) (hv : mult 2 (2*m)=2)
    (he : a (2*m)=2*a (2*m-1)+1) (hq : q.Prime) (hs : s=5*q)
    (h : 2*(2*m)-1=5*s) (hmin : ¬Earlier (2*(2*m)))
    (hp : r.Prime) (hr : 3*r=2*m-1) (ht : mult 2 m=15) :
    mult 2 r=12 ∧ mult 3 r=52 ∧ mult 4 r=108 ∧ mult 4 (r-1)=108 ∧
    (mult 2 (r-1)=9 ∨ mult 2 (r-1)=12) := by
  obtain ⟨_,ha,_,_,hc,_⟩ := five_grid hm hu hv he hq hs h
  have hl := (reset_factors (by omega) hu hv he).2.2.2
  have hy := (exact_before (by omega) hu hv he).2.2.2.1
  have hm' := mult_eq 2 m
  rw [ht] at hm'
  have h₀ := increasing (show 3*s < 4*(r-1) by omega)
  have h₁ := increasing (show 4*(r-1)<4*r by omega)
  have h₂ := OMA.A211384.prime_increment r (by omega) hp
  have h₃ := increasing.id_le (r-1)
  have h₄ := mult_eq 3 r
  rw [hr] at h₄
  rw [mult_eq 3 s,hc] at h₀
  have h₅ := mult_eq 2 (2*r)
  rw [show 2*(2*r)=4*r by omega,mult_eq 2 r] at h₅
  obtain ⟨hw,_,h₆⟩ := sixth_at_prime hm hu hv he hq hs h hmin hp hr ht
  rw [hw] at h₅
  have hl' : 1000 < a (r-1) := lt_of_lt_of_le (by clear * - hr hl;omega : 1000 < r-1) h₃
  have hr' : 1000 < r := by clear * - hr hl;omega
  clear * - hp hr hm h hl' hr' h₀ h₁ h₂ h₄ h₅ h₆ hy ha he hm'
  rcases h₆ with ⟨h₇,h₈⟩|⟨h₇,h₈⟩ <;> rw [h₇] at h₅ <;> rw [h₈] at h₄
  · clear * - ha h₀ h₁ h₂ h₄ h₅ hy hl'
    have h₉ := Nat.lt_of_mul_lt_mul_right (show 26*a (r-1) < mult 4 (r-1)*a (r-1) by
      rw [←mult_eq];linarith only [h₀,h₁,h₂,h₄,h₅,ha,hl'])
    have h₁₀ := Nat.lt_of_mul_lt_mul_right (show mult 4 (r-1)*a (r-1)<28*a (r-1) by
      rw [←mult_eq];linarith only [h₀,h₁,h₂,h₄,h₅,ha,hl'])
    have h₁₁ := (by decide : 2∣a 4).trans (term_dvd (dvd_mul_right 4 (r-1)))
    rw [mult_eq 4 (r-1),show mult 4 (r-1)=27 by omega] at h₁₁
    clear * - hy h₄ h₁₁ h₂
    omega
  have h₉ := Nat.lt_of_mul_lt_mul_right (show 107*a (r-1) < mult 4 (r-1)*a (r-1) by
    rw [←mult_eq];linarith only [h₀,h₁,h₂,h₄,h₅,ha,hl'])
  have h₁₀ := Nat.lt_of_mul_lt_mul_right (show mult 4 (r-1)*a (r-1)<109*a (r-1) by
    rw [←mult_eq];linarith only [h₀,h₁,h₂,h₄,h₅,ha,hl'])
  have h₁₁ : mult 4 (r-1)=108 := by omega
  refine ⟨h₇,h₈,Nat.eq_of_mul_eq_mul_right (pos r hp.pos) (by rw [←mult_eq 4 r,h₅];ring),h₁₁,?_⟩
  have h₁₂ := increasing (show m < 2*(r-1) by omega)
  have h₁₃ := increasing (show 2*(r-1)<2*r by omega)
  rw [mult_eq 2 r,h₇] at h₁₃
  have h₁₅ := Nat.lt_of_mul_lt_mul_right (show 6*a (r-1) < mult 2 (r-1)*a (r-1) by
    rw [←mult_eq];linarith only [h₁₂,h₁₃,hm',h₂,h₄,h₅,he,hl'])
  have h₁₆ := Nat.lt_of_mul_lt_mul_right (show mult 2 (r-1)*a (r-1)<13*a (r-1) by
    rw [←mult_eq];linarith only [h₁₂,h₁₃,hm',h₂,h₄,h₅,he,hl'])
  have h₁₇ : mult 2 (r-1)∣108 := by
    apply Nat.dvd_of_mul_dvd_mul_right (pos (r-1) (by omega))
    rw [←mult_eq,←h₁₁,←mult_eq]
    exact term_dvd (Nat.mul_dvd_mul_right (by decide : 2∣4) _)
  clear * - h₁₅ h₁₆ h₁₇
  interval_cases mult 2 (r-1) <;> omega

end A211384Edge
#print axioms A211384Edge.sixth_four
