import A211384Track22RecoverLogSize

/-!
# Two-sided estimates for a weighted derivative on one of the intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset

variable {U : ℕ → ℤ} {u : ℝ}

noncomputable def weightedLog (b n : ℕ) (U : ℕ → ℤ) (j : ℕ) (u : ℝ) : ℝ :=
  (U j:ℝ) * (logBlock b (logExp n U) 32).eval₂ (Int.castRingHom ℝ) u / u^(n+1)

theorem weightedLog_sign (hn : Even n) (hj : j < 32)
    (hu : u ∈ Set.Ioo ((b+j:ℕ):ℝ) ((b+j+1:ℕ):ℝ)) (U : ℕ → ℤ) :
    0 ≤ weightedLog b n U j u :=
  div_nonneg (logBlock_sign hn hj hu) (pow_nonneg (le_trans (by positivity) hu.1.le) _)

theorem weightedLog_upper (hn : 0 < n) (hj : j < 32) (hb : 2^4096 ≤ b)
    (hu : u ∈ Set.Ioo ((b+j:ℕ):ℝ) ((b+j+1:ℕ):ℝ)) (hv : |(U j:ℝ)| ≤ 2^n) :
    weightedLog b n U j u ≤ 1/2^(3000*n) := by
  have ht : (2:ℝ)^4096 ≤ u := le_trans (by
    exact_mod_cast hb.trans (Nat.le_add_right b j)) hu.1.le
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) ht
  rw [weightedLog,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) ?_
  rw [abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hv (logBlock_upper hn hj hu U) (abs_nonneg _) (by positivity))
      (by positivity)) ?_
  rw [←pow_add,←pow_add]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht _)
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem weightedLog_lower (hn : 0 < n) (he : Even n) (hj : j < 32)
    (hb : b+33 ≤ 2^4097)
    (hu : u ∈ Set.Ioo (((b+j:ℕ):ℝ)+1/4) (((b+j:ℕ):ℝ)+3/4)) (hv : U j ≠ 0) :
    1/2^(9000*n) ≤ weightedLog b n U j u := by
  have hw : u ∈ Set.Ioo ((b+j:ℕ):ℝ) ((b+j+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have ht : u ≤ (2:ℝ)^4097 := hw.2.le.trans (by
    exact_mod_cast ((show b+j+1 ≤ b+33 by omega).trans hb))
  have hu' : 0 < u := lt_of_le_of_lt (Nat.cast_nonneg _) hw.1
  have hs : (1:ℝ) ≤ |(U j:ℝ)| := by exact_mod_cast Int.one_le_abs hv
  rw [weightedLog,←abs_of_nonneg (logBlock_sign (U:=U) he hj hw),abs_mul]
  calc
    _ ≤ 1/2^(256*n) / ((2:ℝ)^4097)^(n+1) := by
      rw [div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [←pow_mul,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by
      refine div_le_div₀ (by positivity) (le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) hs))
        (by positivity) (pow_le_pow_left₀ hu'.le ht _)
      exact logBlock_lower hn hu U

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.weightedLog_sign
#print axioms A211384Rounding.LastFall.weightedLog_upper
#print axioms A211384Rounding.LastFall.weightedLog_lower
