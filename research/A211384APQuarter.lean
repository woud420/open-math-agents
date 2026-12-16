import A211384APSeventhSample
import A211384ShortNinthGrowth
import A211384APFourGrowth

/-!
# At least thirteen times the value at one quarter of the index
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
variable {m n N t r : ℕ}

private theorem forced_even (hm : 1000 ≤ m) (hr : m < r) (hr' : 2∣r)
    (hn : r<N) (he : ¬Earlier N)
    (hb : a (2*r) ≤ 12*a m) (hl : 8*a m < a (2*r)+2) (hu : a r < 2*a m)
    (hs : a r < a (r-1)+a m/20)
    (hg : a (2*r)=a (2*(r-1))+6) : False := by
  have h₀ : m ≤ a m := increasing.id_le _
  have h₁ := increasing (show r-1<r by omega)
  have h₂ := increasing.monotone (show m≤r-1 by omega)
  have h₃ := pos r (by omega)
  have h₄ : 4 ≤ mult 2 r := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a r) (show mult 2 r ≤ 3 by omega)
    rw [←mult_eq] at h'
    omega
  have h₅ : mult 2 r ≤ 12 := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a r) (show 13 ≤ mult 2 r by omega)
    rw [←mult_eq] at h'
    omega
  have h₆ : mult 2 (r-1) ≤ mult 2 r := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a (r-1)) h
    rw [Nat.succ_mul,←mult_eq] at h'
    have hx := Nat.mul_le_mul_left (mult 2 r) (show a r ≤ a (r-1)+a m/20 by omega)
    rw [←mult_eq 2 r,mul_add] at hx
    have := Nat.mul_le_mul_right (a m/20) h₅
    omega
  have h₇ := Nat.mul_le_mul_right (a (r-1)) h₆
  rw [←mult_eq] at h₇
  have h₈ : a (r-1)+2 ≤ a r := by
    by_contra! h
    apply he
    refine ⟨r,hn,by omega,?_,by omega,by omega,by omega⟩
    intro hp
    rcases (Nat.dvd_prime hp).mp hr' with h|h <;> omega
  have h₉ := Nat.mul_le_mul_left (mult 2 r) h₈
  rw [mul_add,←mult_eq 2 r,mul_comm _ 2] at h₉
  omega

theorem quarter_big (hm : 2^127 ≤ m) (hb : 63*m≤16*n)
    (hn : n≤N) (he : ¬Earlier N) : 12*a m < a n := by
  by_contra! hx
  obtain ⟨t,hp,hr,hl,hu,ht,hs,ha⟩ := Seventh.steady_half hm n (by omega) hx
  have ht₀ := (show 1000≤2^127 by decide).trans hm
  let r := (3*t-1)/2
  have hr₀ : m < r := by unfold r;omega
  have hr₁ : 2∣r := by unfold r;omega
  have hr₂ : 2*r=3*t-1 := by unfold r;omega
  have hr₃ : 2*(r-1)=3*(t-1) := by omega
  have h₀ := two_ninth (hm.trans hr₀.le) (by omega) hn he
  have h₁ := Four.triple_gap (by omega) hp hr hs
  have h₂ := scale_constant_dvd (by omega) hp hs
  rw [show a 3=4 by decide] at h₂
  have h₃ := increasing hl
  have h₄ := increasing hu
  have h₅ := Nat.lt_of_mul_lt_mul_right (show mult 3 t * a t < 12*a t by rw [←mult_eq];omega)
  have h₆ : mult 3 t=8 := by omega
  have h₇ := (by decide : 6∣a 4).trans (term_dvd (show 4∣3*t-1 by omega))
  have h₈ := (by decide : 6∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₉ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₁₀ := increasing (show 3*t-1<3*t by omega)
  have h₁₁ : a (3*t) = a (3*(t-1)) + 8 := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,h₆,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  have h₁₂ : a (3*t)=8*a t := by rw [mult_eq 3 t,h₆]
  exact forced_even ht₀ hr₀ hr₁ (by omega) he (by rw [hr₂];omega) (by rw [hr₂];omega)
    (by omega) ha (by rw [hr₂,hr₃];omega)

theorem quarter_growth (hm : 200 ≤ m) (hn : 4*m≤N) (he : ¬Earlier N) : 13 ≤ mult 4 m := by
  by_cases h : 2^127 ≤ m
  · have h₀ := quarter_big h (by omega) hn he
    rw [mult_eq 4 m] at h₀
    exact Nat.lt_of_mul_lt_mul_right h₀
  have h₀ := forty_three hm (by norm_num at *;omega)
  rw [mult_eq 4 m] at h₀
  exact (by decide : 13 ≤ 43).trans (Nat.le_of_mul_le_mul_right h₀ (pos m (by omega)))

end A211384AP
#print axioms A211384AP.quarter_big
#print axioms A211384AP.quarter_growth
