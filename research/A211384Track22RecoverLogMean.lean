import A211384Track22RecoverLogRate

/-!
# The weighted difference is positive for every nonzero coordinate
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset

variable {U : ℕ → ℤ} {x y : ℝ}

noncomputable def logDiff (b n : ℕ) (U : ℕ → ℤ) (j : ℕ) (x y : ℝ) :=
  (U j:ℝ) * (logPrimitive (logBlock b (logExp n U) 32) n y -
    logPrimitive (logBlock b (logExp n U) 32) n x)

noncomputable def logMass (b n : ℕ) (U : ℕ → ℤ) (j : ℕ) :=
  logDiff b n U j (b+j:ℕ) (b+j+1:ℕ)

theorem logDiff_mean (hx : 0 < x) (hy : x < y) (b n : ℕ) (U : ℕ → ℤ) (j : ℕ) :
    ∃ u ∈ Set.Ioo x y, logDiff b n U j x y = weightedLog b n U j u * (y-x) := by
  let P := logBlock b (logExp n U) 32
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (logPrimitive P n)
    (fun u => P.eval₂ (Int.castRingHom ℝ) u / u^(n+1)) hy
    (fun u hu => (logPrimitive_deriv (hx.trans_le hu.1) P n).continuousAt.continuousWithinAt)
    (fun u hu => logPrimitive_deriv (hx.trans hu.1) P n)
  refine ⟨u,hu,?_⟩
  rw [logDiff,weightedLog, mul_div_assoc,mul_assoc,he,div_mul_cancel₀ _ (sub_pos.mpr hy).ne']

theorem logDiff_nonneg (hn : Even n) (hj : j < 32) (hb : 0 < b)
    (hx : ((b+j:ℕ):ℝ) ≤ x) (hy : y ≤ ((b+j+1:ℕ):ℝ)) (h : x < y) (U : ℕ → ℤ) :
    0 ≤ logDiff b n U j x y := by
  obtain ⟨u,hu,he⟩ := logDiff_mean (lt_of_lt_of_le (by positivity) hx) h b n U j
  rw [he]
  exact mul_nonneg (weightedLog_sign hn hj ⟨hx.trans_lt hu.1,hu.2.trans_le hy⟩ U)
    (sub_nonneg.mpr h.le)

theorem logMass_le (hn : 0 < n) (hj : j < 32) (hb : 2^4096 ≤ b)
    (hv : |(U j:ℝ)| ≤ 2^n) : logMass b n U j ≤ 1/2^(3000*n) := by
  have hh : 0 < b := lt_of_lt_of_le (Nat.pow_pos (by decide)) hb
  have ha : ((b+j:ℕ):ℝ) < ((b+j+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self _
  obtain ⟨u,hu,he⟩ := logDiff_mean (by positivity) ha b n U j
  rw [logMass,he,Nat.cast_succ,add_sub_cancel_left,mul_one]
  exact weightedLog_upper hn hj hb hu hv

theorem logMass_ge (hn : 0 < n) (he : Even n) (hj : j < 32)
    (hb : 0 < b) (hb' : b+33 ≤ 2^4097) (hv : U j ≠ 0) :
    1/2^(9000*n+1) ≤ logMass b n U j := by
  let t : ℝ := (b+j:ℕ)
  have ht : 0 < t := Nat.cast_pos.mpr (hb.trans_le (Nat.le_add_right b j))
  have ha : ((b+j+1:ℕ):ℝ) = t+1 := Nat.cast_succ _
  have h₁ := logDiff_nonneg he hj hb le_rfl
    (show t+1/4 ≤ ((b+j+1:ℕ):ℝ) by rw [ha];linarith)
    (show t < t+1/4 by linarith) U
  have h₂ := logDiff_nonneg he hj hb (show t ≤ t+3/4 by linarith)
    le_rfl (show t+3/4 < ((b+j+1:ℕ):ℝ) by rw [ha];linarith) U
  obtain ⟨u,hu,h⟩ := logDiff_mean (show 0 < t+1/4 by linarith)
    (show t+1/4 < t+3/4 by linarith) b n U j
  have h₃ : 1/2^(9000*n+1) ≤ logDiff b n U j (t+1/4) (t+3/4) := by
    rw [h,show t+3/4-(t+1/4)=1/2 by ring,pow_succ,←div_div,div_eq_mul_one_div (1/_)]
    exact mul_le_mul_of_nonneg_right (weightedLog_lower hn he hj hb' hu hv) (by norm_num)
  apply h₃.trans
  unfold logMass logDiff at *
  change _ ≤ (U j:ℝ)*(_ - _)
  linear_combination h₁ + h₂

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logDiff_mean
#print axioms A211384Rounding.LastFall.logDiff_nonneg
#print axioms A211384Rounding.LastFall.logMass_le
#print axioms A211384Rounding.LastFall.logMass_ge
