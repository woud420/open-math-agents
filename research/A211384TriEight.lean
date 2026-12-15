import A211384EdgeThreePrimes
import A211384EdgeHalfGrowth

/-!
# A lower bound at scale four before the first counterexample
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

variable {t s m N : ℕ}

theorem low_prime (ht : 14 ≤ t) (hp : t.Prime) (hn : 3*t < N) (he : ¬Earlier N)
    (hl : a (3*t) < 8*a t) :
    mult 2 t = 3 ∧ mult 2 (t-1) = 2 := by
  have h₀ := OMA.A211384.prime_increment t (by omega) hp
  have h₁ := increasing (show 2*t < 3*(t-1) by omega)
  have h₂ := increasing (show 3*(t-1) < 3*t by omega)
  have h₃ : t-1 ≤ a (t-1) := increasing.id_le _
  have h₄ := prime_multiple hp (by omega)
  have h₅ := mult_lower hp.pos 2
  have h₆ : t%3=2 := by
    by_contra h
    exact hl.not_ge (triple_eight ht hp hn he h)
  have ha : mult 2 t=3 := by
    by_contra! h
    have hb := Nat.mul_le_mul_right (a t) (show 6 ≤ mult 2 t by omega)
    rw [←mult_eq] at hb
    have hc : mult 3 t=7 := by
      rw [mult_eq 3 t] at hl h₂
      exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hl))
        (Nat.lt_of_mul_lt_mul_right (hb.trans_lt (h₁.trans h₂)))
    have hd : mult 3 (t-1)=7 := by
      by_contra! hh
      rcases (show mult 3 (t-1) ≤ 6 ∨ 8 ≤ mult 3 (t-1) by omega) with h'|h' <;>
        have := Nat.mul_le_mul_right (a (t-1)) h' <;>
        rw [←mult_eq] at this <;> rw [mult_eq 3 t,hc] at h₂ <;> omega
    have hf := (by decide : 4∣a 3).trans (term_dvd (dvd_mul_right 3 t))
    have hg := (by decide : 4∣a 3).trans (term_dvd (dvd_mul_right 3 (t-1)))
    rw [mult_eq 3 t,hc] at hf
    rw [mult_eq 3 (t-1),hd] at hg
    omega
  have hb := increasing (show 2*(t-1)<2*t-1 by omega)
  have hc := increasing (show 2*t-1<2*t by omega)
  rw [mult_eq 2 t,ha] at hc
  have hd := mult_lower (show 0<t-1 by omega) 2
  refine ⟨ha,?_⟩
  by_contra! hh
  have hf := Nat.mul_le_mul_right (a (t-1)) (show 3 ≤ mult 2 (t-1) by omega)
  rw [←mult_eq] at hf
  by_cases hg : a (2*t-1)=a (2*(t-1))+1
  · apply he
    refine ⟨2*t-1,by omega, by omega,?_,by omega,by omega,?_⟩
    · exact fun h => ((Nat.dvd_prime h).mp (by omega : 3∣2*t-1)).elim (by omega) (by omega)
    rwa [show 2*t-1-1=2*(t-1) by omega]
  apply he
  refine ⟨2*t,by omega,by omega,?_,by omega,by omega,?_⟩
  · exact fun h => ((Nat.dvd_prime h).mp (dvd_mul_right 2 t)).elim (by omega) (by omega)
  rw [mult_eq 2 t,ha]
  omega

theorem eight_interior (hm : 2250000 ≤ m) (hn : 4*m ≤ N) (he : ¬Earlier N) :
    8*a m < a (4*m) := by
  by_contra! hl
  obtain ⟨r,s,t,hr,hs,ht,h₀,h₁,h₂,h₃⟩ := A211384EdgeBertrand.three hm
  have h (u : ℕ) (hu : u.Prime) (hx : m<u) (hy : u≤t) :
      mult 2 u=3 ∧ mult 2 (u-1)=2 ∧ 5*a u<8*a m := by
    have h₄ := increasing hx
    have h₅ := increasing (show 3*u<4*m by omega)
    have h₆ := prime_triple (by omega) hu (by omega) he
    obtain ⟨h₇,h₈⟩ := low_prime (by omega) hu (by omega) he (by omega)
    exact ⟨h₇,h₈,by omega⟩
  obtain ⟨hr₁,_,_⟩ := h r hr h₀ (by omega)
  obtain ⟨hs₁,hs₂,_⟩ := h s hs (by omega) (by omega)
  obtain ⟨_,ht₂,ht₃⟩ := h t ht (by omega) le_rfl
  have h₄ := increasing.monotone (show 2*r ≤ 2*(s-1) by omega)
  have h₅ := increasing.monotone (show 2*s ≤ 2*(t-1) by omega)
  rw [mult_eq 2 r,hr₁,mult_eq 2 (s-1),hs₂] at h₄
  rw [mult_eq 2 s,hs₁,mult_eq 2 (t-1),ht₂] at h₅
  have h₆ := increasing h₀
  have h₇ := increasing (show s-1<s by omega)
  have h₈ := increasing (show t-1<t by omega)
  omega

end A211384Tri
#print axioms A211384Tri.low_prime
#print axioms A211384Tri.eight_interior
