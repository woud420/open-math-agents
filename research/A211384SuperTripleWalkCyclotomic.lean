import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import A211384SuperTripleWalkFactors

/-!
# Routes between consecutive indices via cyclotomic factors
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Walk
variable {n k u v i D : ℕ}

open Polynomial Finset

noncomputable def factor (t d : ℕ) := ((cyclotomic d ℤ).eval (t:ℤ)).natAbs

theorem factor_prod (ht : 1<t) (hk : 0<k) :
    (∏ d ∈ k.divisors, factor t d) + 1 = t^k := by
  unfold factor
  rw [← Int.natAbs_prod, ← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hk ℤ,
    eval_sub,eval_pow,eval_X,eval_one]
  have h₁ : 1 ≤ (t:ℤ)^k := one_le_pow₀ (by exact_mod_cast ht.le)
  have h₂ : 0 ≤ (t:ℤ)^k-1 := by omega
  zify
  rw [abs_of_nonneg h₂]
  ring

theorem factor_limit (ht : 1<t) (hk : 0<k) (hd : d ∈ k.divisors) (hs : 2^k.totient ≤ t) :
    0 < factor t d ∧ factor t d ≤ t^(k.totient+1) := by
  have h : 0 < (cyclotomic d ℤ).eval (t:ℤ) := cyclotomic_pos' d (by exact_mod_cast ht)
  have hc : (factor t d:ℝ) = (cyclotomic d ℝ).eval (t:ℝ) := by
    have he := cyclotomic.eval_apply (t:ℤ) d (algebraMap ℤ ℝ)
    simp only [eq_intCast,Int.cast_natCast] at he
    rw [he,factor,Nat.cast_natAbs,abs_of_pos (by exact_mod_cast h)]
  refine ⟨Int.natAbs_pos.mpr h.ne',?_⟩
  have he := Nat.le_of_dvd (Nat.totient_pos.mpr hk) (Nat.totient_dvd_of_dvd
    (Nat.mem_divisors.mp hd).1)
  have hh : factor t d ≤ (t+1)^d.totient := by
    have hx := cyclotomic_eval_le_add_one_pow_totient (by exact_mod_cast ht : (1:ℝ)<t) d
    rw [←hc] at hx
    exact_mod_cast hx
  calc
    _ ≤ (t+1)^d.totient := hh
    _ ≤ (2*t)^k.totient := (Nat.pow_le_pow_left (by omega : t+1≤2*t) _).trans
      (Nat.pow_le_pow_right (by omega) he)
    _ ≤ _ := by rw [mul_pow,pow_succ']; exact Nat.mul_le_mul_right _ hs

theorem route_power (ht : 1<t) (hk : 0<k) (hs : 2^k.totient ≤ t) :
    Route (t^k-1) (t^(k+k.totient+2)) (t^k) (t^k-1) (k.divisors.card+1) := by
  have hu : 0<t^k := pow_pos (by omega) _
  have hh : t^k < t^k*t := by simpa using Nat.mul_lt_mul_of_pos_left ht hu
  have he := replace_all ht (by decide : 0<1)
    (show 1≤t^(k.totient+1) from pow_pos (by omega : 0<t) _)
    (show t^k ≤ 1*t^k by simp) (by simpa using hh) k.divisors (factor t)
    (fun _ hd => factor_limit ht hk hd hs) (by simpa using factor_prod ht hk)
  rwa [one_mul,←pow_succ,←pow_add,show k+1+(k.totient+1)=k+k.totient+2 by omega] at he

end Walk

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Walk.factor_prod
#print axioms SuperGrowth.Triple.Walk.factor_limit
#print axioms SuperGrowth.Triple.Walk.route_power
