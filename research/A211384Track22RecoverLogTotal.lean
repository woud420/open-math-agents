import A211384Track22RecoverLogMean

/-!
# Combining the integral estimates after clearing denominators
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset

variable {U : ℕ → ℤ}

noncomputable def logTotal (b n : ℕ) (U : ℕ → ℤ) : ℝ :=
  (Nat.lcmUpto (128*n):ℝ)*∑ j ∈ range 32, logMass b n U j

theorem logDen_le (n : ℕ) : (Nat.lcmUpto (128*n):ℝ) ≤ 2^(1280*n) := by
  rw [show 1280*n=10*(128*n) by ring]
  exact_mod_cast tie_lcm_limit _

theorem logTotal_le (hn : 0 < n) (hb : 2^4096 ≤ b)
    (hv : ∀ j < 32, |(U j:ℝ)| ≤ 2^n) : logTotal b n U ≤ 1/2 := by
  have ht : (∑ j ∈ range 32, logMass b n U j) ≤ 32*(1/2^(3000*n)) := by
    refine le_trans (sum_le_sum (fun j hj =>
      logMass_le hn (mem_range.mp hj) hb (hv j (mem_range.mp hj)))) ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  rw [logTotal]
  refine le_trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (logDen_le n) (by positivity)) ?_
  rw [←mul_assoc,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,show (32:ℝ)=2^5 by norm_num,←pow_add,←pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem logTotal_ge (hn : 0 < n) (he : Even n) (hj : j < 32)
    (hb : 0 < b) (hb' : b+33 ≤ 2^4097) (hv : U j ≠ 0) :
    1/2^(9000*n+1) ≤ logTotal b n U := by
  have hh (i : ℕ) (hi : i ∈ range 32) : 0 ≤ logMass b n U i :=
    logDiff_nonneg he (mem_range.mp hi) hb le_rfl le_rfl
      (by exact_mod_cast Nat.lt_succ_self _) U
  exact (logMass_ge hn he hj hb hb' hv).trans
    ((single_le_sum hh (mem_range.mpr hj)).trans
      (le_mul_of_one_le_left (sum_nonneg hh) (by exact_mod_cast Nat.lcmUpto_pos _)))

noncomputable def logLinear (b : ℕ) (U : ℕ → ℤ) : ℝ :=
  ∑ j ∈ range 32, (U j:ℝ) * (Real.log (b+j+1:ℕ) - Real.log (b+j:ℕ))

noncomputable def logLeading (b n : ℕ) (U : ℕ → ℤ) : ℝ :=
  (Nat.lcmUpto (128*n):ℝ)*((logBlock b (logExp n U) 32).coeff n:ℝ)

theorem logLeading_le (hn : 0 < n) (hb : b+33 ≤ 2^4097) (U : ℕ → ℤ) :
    |logLeading b n U| ≤ 2^(530000*n) := by
  rw [logLeading,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have ht := logBlock_height (fun i => (logExp_bounds hn U i).2)
    (m:=32) (b:=b) hb n
  have ht' : |((logBlock b (logExp n U) 32).coeff n:ℝ)| ≤
      ((2:ℝ)^4097)^(4*32*n) := by
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast ht
  apply le_trans (mul_le_mul (logDen_le n) ht' (abs_nonneg _) (by positivity))
  rw [←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logDen_le
#print axioms A211384Rounding.LastFall.logTotal_le
#print axioms A211384Rounding.LastFall.logTotal_ge
#print axioms A211384Rounding.LastFall.logLeading_le
