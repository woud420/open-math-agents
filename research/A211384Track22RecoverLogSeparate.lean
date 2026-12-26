import A211384Track22RecoverLogTotal

/-!
# An elementary separation bound for a block of 32 consecutive logarithmic ratios
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset

variable {U : ℕ → ℤ}

theorem logMass_clear (hn : 0 < n) (hb : 0 < b) (hj : j < 32) (U : ℕ → ℤ) :
    ∃ r : ℤ, (Nat.lcmUpto (128*n):ℝ)*logMass b n U j =
      logLeading b n U * ((U j:ℝ)*(Real.log (b+j+1:ℕ) - Real.log (b+j:ℕ))) + r := by
  have he := logExp_bounds hn U
  have hp := logBlock_degree (fun i => (he i).2) b 32
  have hh : 0 < b+j := by omega
  obtain ⟨r,hr⟩ := clear_at hh (logBlock_clear (he j).1 hj (Or.inl rfl)) hp
  obtain ⟨s,hs⟩ := clear_at (Nat.succ_pos _) (logBlock_clear (he j).1 hj (Or.inr rfl)) hp
  refine ⟨U j*(s-r),?_⟩
  rw [logMass,logDiff,mul_left_comm,mul_sub,hs,hr,Int.cast_mul,Int.cast_sub,logLeading]
  ring

theorem logTotal_clear (hn : 0 < n) (hb : 0 < b) (U : ℕ → ℤ) :
    ∃ r : ℤ, logTotal b n U = logLeading b n U * logLinear b U + r := by
  choose! g hg using fun j (hj : j ∈ range 32) => logMass_clear hn hb (mem_range.mp hj) U
  refine ⟨∑ j ∈ range 32, g j,?_⟩
  rw [logTotal,mul_sum,logLinear,mul_sum,Int.cast_sum,←sum_add_distrib]
  exact sum_congr rfl hg

theorem logSeparation (hn : 0 < n) (he : Even n) (hb : 2^4096 ≤ b) (hb' : b+33 ≤ 2^4097)
    (hv : ∀ j < 32, |(U j:ℝ)| ≤ 2^n) (hj : j < 32) (hu : U j ≠ 0) :
    1/2^(540000*n) ≤ |logLinear b U| := by
  have h : 0 < b := lt_of_lt_of_le (Nat.pow_pos (by decide)) hb
  have ha := logTotal_ge hn he hj h hb' hu
  have ht := logTotal_le hn hb hv
  obtain ⟨r,hr⟩ := logTotal_clear hn h U
  have hh : logTotal b n U ≤ |logLeading b n U * logLinear b U| := by
    rcases le_or_gt r 0 with hr'|hr'
    · have hh : (r:ℝ) ≤ 0 := by exact_mod_cast hr'
      exact le_trans (by linarith only [hr,hh]) (le_abs_self _)
    have hh : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    exact le_trans (by linarith only [hr,ht,hh]) (neg_le_abs _)
  rw [abs_mul] at hh
  have hw := ha.trans (hh.trans (mul_le_mul_of_nonneg_right
    (logLeading_le hn hb' U) (abs_nonneg _)))
  calc
    _ ≤ (1/2^(9000*n+1))/(2:ℝ)^(530000*n) := by
      rw [div_div,←pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ _ := (div_le_iff₀' (by positivity)).mpr hw

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logMass_clear
#print axioms A211384Rounding.LastFall.logTotal_clear
#print axioms A211384Rounding.LastFall.logSeparation
