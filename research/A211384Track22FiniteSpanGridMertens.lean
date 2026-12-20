import A211384Track22FiniteSpanGridMedium

/-!
# Euler weight of a sparse set of medium primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem span_grid_mertens_one (hm : 2≤m) (hr : m^2≤r) :
    Real.log r/(r+1:ℝ) ≤ 2/(m:ℝ) := by
  have hm' : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hr' : (m:ℝ)^2≤r := by exact_mod_cast hr
  have hr'' : (0:ℝ)<r := lt_of_lt_of_le (pow_pos hm' _) hr'
  have h₀ := Real.log_le_sub_one_of_pos (div_pos hr'' (pow_pos hm' 2))
  rw [Real.log_div hr''.ne' (pow_pos hm' 2).ne',Real.log_pow] at h₀
  norm_num at h₀
  have h₁ := Real.log_le_sub_one_of_pos hm'
  have h₂ : 1≤(r:ℝ)/(m:ℝ)^2 := (le_div_iff₀ (by positivity)).2 (by simpa)
  have hm'' : (2:ℝ)≤m := by exact_mod_cast hm
  have h₃ : 2*((m:ℝ)-1)≤2*((m:ℝ)-1)*(r/(m:ℝ)^2) :=
    le_mul_of_one_le_right (by linarith) h₂
  have h₄ : Real.log r ≤ 2*(m:ℝ)*(r/(m:ℝ)^2) := by linarith
  apply (div_le_div_iff₀ (by positivity) hm').mpr
  refine le_trans (mul_le_mul_of_nonneg_right h₄ hm'.le) ?_
  field_simp
  nlinarith

open Finset

theorem span_grid_mertens (hd : x∣z) (hz : 0<z) (hm : 2≤m)
    (hc : (x.primeFactors.filter (fun r=>2<r ∧ r≤(z.log2+1)^2)).card<m) :
    (∑ p∈x.primeFactors, Real.log p/(p+1:ℝ)) ≤ 2*Real.log m + 13 := by
  let U := z.log2+1
  let S := x.primeFactors
  let H := S.filter (fun r=>2<r ∧ r≤U^2)
  have hu : (0:ℝ)<U := by positivity
  have hm' : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hs : ∀ p∈S,Nat.Prime p := fun p hp=>(Nat.mem_primeFactors.mp hp).1
  have hh : (∑ p∈S, Real.log p) ≤ U := by
    rw [←Real.log_prod (f:=fun p:ℕ=>(p:ℝ))
      (fun p hp => by exact_mod_cast (hs p hp).ne_zero),←Nat.cast_prod]
    have hp' := prod_pos (s:=S) (f:=fun p=>p) (fun p hp=>(hs p hp).pos)
    have h₀ := Nat.le_of_dvd hz (Nat.dvd_trans (Nat.prod_primeFactors_dvd x) hd)
    exact le_trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr h₀))
      (by simpa [U] using tie_euler_log hz)
  have h₁ : (∑ p∈S, Real.log p/(U:ℝ)) ≤ 1 := by
    rw [←Finset.sum_div]
    exact (div_le_iff₀ hu).mpr (by simpa)
  have hl : (∑ p∈S with p ≤ m^2, OffsetSieve.cost p) ≤ 2*Real.log m + 10 := by
    have h₀ := (OffsetSieve.mert_bounds (Nat.pow_pos (by omega : 0<m) (n:=2))).2
    rw [Nat.cast_pow,Real.log_pow] at h₀
    norm_num at h₀
    apply le_trans _ h₀
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,hs _ (mem_filter.mp hp).1⟩
    exact fun p hp _ => OffsetSieve.cost_nonneg (Nat.mem_primesLE.mp hp).2
  have hm'' : (∑ _∈H, 2/(m:ℝ)) ≤ 2 := by
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc]
    have h₂ : (H.card:ℝ)≤m := by exact_mod_cast hc.le
    exact (div_le_iff₀ hm').mpr (by linarith)
  apply le_trans _ (show (∑ p∈S with p ≤ m^2, OffsetSieve.cost p) +
      (∑ _∈H, 2/(m:ℝ)) + (∑ p∈S, Real.log p/(U:ℝ)) ≤ 2*Real.log m + 13 by linarith)
  unfold H
  rw [sum_filter,sum_filter,←Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h₀ := (hs p hp).one_lt
  have h₂ := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast h₀.le)
  have h₃ : 0≤Real.log p/(U:ℝ) := div_nonneg h₂ hu.le
  have h₄ : (1:ℝ)<p := by exact_mod_cast h₀
  by_cases h₅ : p≤m^2
  · rw [if_pos h₅]
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ ?_) h₃
    · unfold OffsetSieve.cost
      exact div_le_div_of_nonneg_left h₂ (by linarith) (by linarith)
    split <;> positivity
  rw [if_neg h₅,zero_add]
  split
  · exact le_add_of_le_of_nonneg (span_grid_mertens_one hm (by omega)) h₃
  rename_i h₆
  rw [zero_add]
  have h₇ := Nat.le_self_pow (by decide : (2:Nat)≠0) m
  have h₈ := Nat.le_self_pow (by decide : (2:Nat)≠0) U
  exact div_le_div_of_nonneg_left h₂ hu (by exact_mod_cast (by omega : U≤p+1))

end A211384Rounding
#print axioms A211384Rounding.span_grid_mertens_one
#print axioms A211384Rounding.span_grid_mertens
