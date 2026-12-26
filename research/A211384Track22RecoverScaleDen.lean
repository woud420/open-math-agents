import A211384Track22RecoverChainUpper

/-!
# A sharper common denominator for comparing the doubling and tripling scales
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset Polynomial Real

theorem scale_den : ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) ≤ 3^n := by
  have ht := ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop
    (by decide : Nat.Coprime 1 1)
  have hg : ((Nat.totient 1:ℝ))⁻¹ < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  filter_upwards [(ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (gt_mem_nhds hg),eventually_gt_atTop 0] with n hn hp
  simp only [Function.comp_apply,Nat.modEq_one,filter_true,
    ←Chebyshev.psi_eq_sum_Icc,Chebyshev.psi_eq_log_lcmUpto] at hn
  apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos n) (by positivity)).mp
  rw [Real.log_pow,mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp hn).le

theorem scale_clear_at {P : ℤ[X]} (hv : 0 < v) (hc : clears P n v)
    (hp : P.natDegree ≤ n+w) (hw : n ≤ w) :
    ∃ r : ℤ, (Nat.lcmUpto w:ℝ)*logPrimitive P n v =
      (Nat.lcmUpto w:ℝ)*(P.coeff n:ℝ)*Real.log v+r := by
  let D : ℝ := Nat.lcmUpto w
  let f (j : ℕ) : ℝ := D*((P.coeff j:ℝ)*logAtom ((j:ℤ)-n) v)
  let T := range (P.natDegree+1)
  have hh : ∀ j ∈ T, ∃ r : ℤ, f j =
      (if j=n then D*(P.coeff n:ℝ)*Real.log v else 0)+r := by
    intro j hj
    by_cases he : j=n
    · subst j
      exact ⟨0,by simp [f,logAtom,mul_assoc]⟩
    have hj' : (j:ℤ)-n ≠ 0 := by omega
    have hu : (j:ℤ)-n ∣ (Nat.lcmUpto w:ℤ) :=
      Int.dvd_natCast.mpr (tie_lcm_dvd (by omega) (by have := mem_range.mp hj;omega))
    obtain ⟨m,hm⟩ := hu
    obtain ⟨b,hb⟩ := hc j
    have h₁ : (Nat.lcmUpto w:ℝ) = ((j:ℤ)-n:ℤ)* (m:ℝ) := by exact_mod_cast hm
    have h₂ : (P.coeff j:ℝ) * (v:ℝ)^j = (v:ℝ)^n*b := by exact_mod_cast hb
    have h₃ : ((j:ℤ)-n:ℤ) ≠ 0 := hj'
    have h₄ : ((j:ℤ)-n:ℤ) ≠ (0:ℝ) := by exact_mod_cast h₃
    have h₅ : (v:ℝ) ≠ 0 := by positivity
    refine ⟨m*b,?_⟩
    unfold f D
    rw [if_neg he,zero_add,logAtom,if_neg hj',zpow_sub₀ h₅,zpow_natCast,zpow_natCast,h₁,
      Int.cast_mul]
    field_simp
    linear_combination (m:ℝ)*h₂
  choose! g hg using hh
  refine ⟨∑ j ∈ T, g j,?_⟩
  rw [logPrimitive,Finset.sum_apply,mul_sum,Int.cast_sum]
  have hsum := sum_congr (rfl : T=T) hg
  rw [sum_add_distrib,sum_ite_eq'] at hsum
  change (∑ j ∈ T, f j) = _
  rw [hsum]
  by_cases ht : n ∈ T
  · rw [if_pos ht]
  have he := coeff_eq_zero_of_natDegree_lt
    (by have := not_lt.mp (mt mem_range.mpr ht);omega : P.natDegree < n)
  rw [if_neg ht,he,Int.cast_zero,mul_zero,zero_mul]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_den
#print axioms A211384Rounding.LastFall.scale_clear_at
