import A211384APFourSample
import A211384DilationGrid47

/-!
# Quantitative growth from primes congruent to three modulo four
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

namespace Four
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
variable {m n t : ℕ}

theorem triple_gap (ht : 3 ≤ t) (hp : t.Prime) (hr : t%4=3)
    (hs : mult 3 (t-1) = mult 3 t) :
    8 ≤ mult 3 t := by
  have h₀ := scale_constant_dvd ht hp hs
  rw [show a 3=4 by decide] at h₀
  have h₁ := (by decide : 6∣a 4).trans (term_dvd (show 4∣3*t-1 by omega))
  have h₂ := (by decide : 6∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₃ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₄ := increasing (show 3*t-1<3*t by omega)
  have h₅ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t ht hp,mul_add,mul_one]
  omega

theorem triple_growth (hm : 2^127 ≤ m) (hb : 18*m≤5*n) :
    8*a m < a n := by
  by_contra! hx
  obtain ⟨t,hp,hr,hl,hu,hs⟩ := sample (d:=3) (by decide) (by decide) hm hb hx
  have h₀ := triple_gap (by norm_num at hm;omega) hp hr (hs 3 (by decide) le_rfl)
  have h₁ := Nat.mul_le_mul_right (a t) h₀
  rw [←mult_eq] at h₁
  have := increasing hl
  have := increasing hu
  omega

theorem fourth_growth (hm : 200 ≤ m) : 9 ≤ mult 4 m := by
  by_cases h : 2^127 ≤ m
  · have h₀ := triple_growth h (show 18*m ≤ 5*(4*m) by omega)
    rw [mult_eq 4 m] at h₀
    exact Nat.lt_of_mul_lt_mul_right h₀
  have h₀ := forty_three hm (by norm_num at *;omega)
  rw [mult_eq 4 m] at h₀
  exact (by decide : 9 ≤ 43).trans (Nat.le_of_mul_le_mul_right h₀ (pos m (by omega)))

end Four

end A211384AP
#print axioms A211384AP.Four.triple_gap
#print axioms A211384AP.Four.triple_growth
#print axioms A211384AP.Four.fourth_growth
