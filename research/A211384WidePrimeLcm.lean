import A211384WidePrimeDeep
import A211384BoxConclusion

/-!
# Forcing first appearances beyond a logarithmic scale

The variable prime-box inequality controls every term through k(p)p,
with k(p) of size p^(1/400). All qj≤p⌊log p/10000⌋ with q>p
are covered by q times one least common multiple. Its size is
small enough to use that inequality. Larger q need no covering.
-/

namespace A211384Wide
open A211384Box Filter Finset Topology Chebyshev
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2100000

noncomputable def depth (p : ℕ) := ⌊Real.log p / 10000⌋₊

theorem depth_large : Tendsto depth atTop atTop := by
  have h₀ := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact tendsto_nat_floor_atTop.comp (h₀.atTop_div_const (by norm_num : (0:ℝ)<10000))

theorem depth_lcm :
    ∀ᶠ p : ℕ in atTop, depth p * Nat.lcmUpto (depth p) ≤ k p := by
  filter_upwards [eventually_ge_atTop 2,depth_large.eventually (eventually_ge_atTop 1),
    k_atTop.eventually (eventually_ge_atTop 4),A211384Vaughan.scale_pos]
    with p hp hd hk hs
  have h₀ : 0<(k p:ℝ) := by positivity
  have h₁ : 0<(depth p:ℝ) := by positivity
  have h₂ : (depth p:ℝ)≤Real.log p/10000 := Nat.floor_le (div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1≤p by omega))) (by norm_num))
  have h₃ := Real.log_le_log (by positivity : (0:ℝ)<p) (k_upper (by omega) hs)
  rw [Real.log_pow,Real.log_mul (by norm_num) h₀.ne'] at h₃
  norm_num at h₃
  have h₄ := Real.log_le_log (by norm_num : (0:ℝ)<4)
    (show (4:ℝ)≤k p by exact_mod_cast hk)
  have h₅ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h₆ := Real.log_le_sub_one_of_pos h₁
  have h₇ := psi_le_const_mul_self h₁.le
  rw [psi_eq_log_lcmUpto] at h₇
  have h₈ : (0:ℝ)<Nat.lcmUpto (depth p) := by exact_mod_cast Nat.lcmUpto_pos _
  have h₉ : Real.log ((depth p:ℝ)*Nat.lcmUpto (depth p))≤Real.log (k p) := by
    rw [Real.log_mul h₁.ne' h₈.ne']
    linarith only [h₁,h₂,h₃,h₄,h₆,h₇,mul_le_mul_of_nonneg_right h₅ h₁.le]
  exact_mod_cast (Real.log_le_log_iff (by positivity) h₀).mp h₉

theorem deep_all :
    ∀ᶠ p : ℕ in atTop, ∀ e : ℕ, 22≤e → a (p^2)=a p^e → window p≤a p →
      ∀ q t : ℕ, p<q → q.Prime → 0<t → p*(p-1)≤q*t → q*t<p^2 →
      a (p^2) < deepSources q t (p*depth p)^4 ∨
      p*depth p<q ∧ a (p^2)<headMass p q t^2 ∨
      p*depth p<q ∧ p*(p-1)>(q-1)*t := by
  filter_upwards [eventually_ge_atTop 3,depth_lcm,retained,
    variable_scale A211384Vaughan.uniform,k_pos] with p hp hd hr hs hk e he ha hw q t hq hq' ht hl hu
  have h₀ := hr e 1 (by omega) ha (by simpa using hw) q t hq hq' ht hl hu
  have ht' : t<p := Nat.lt_of_mul_lt_mul_left
    (show p*t<p*p by rw [←sq];exact (Nat.mul_lt_mul_of_pos_right hq ht).trans hu)
  by_cases h : q≤p*depth p
  · left
    have h₁ := hs.resolve_right (by
      have h₁ := SuperGrowth.increasing.monotone (Nat.le_mul_of_pos_left p hk)
      unfold window at hw
      omega)
    have h₂ : q*Nat.lcmUpto (depth p)≤k p*p := calc
      _ ≤ p*depth p*Nat.lcmUpto (depth p) := Nat.mul_le_mul_right _ h
      _ = p*(depth p*Nat.lcmUpto (depth p)) := by rw [mul_assoc]
      _ ≤ _ := by rw [mul_comm (k p)];exact Nat.mul_le_mul_left p hd
    apply deep_budget (Nat.lcmUpto_pos _) hq hq' (by omega) ht ht'
      ((Nat.pow_le_pow_left (SuperGrowth.increasing.monotone h₂) 2).trans h₁.le) h₀
    intro j hj hj'
    have hj₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hj).1 ht
    have hj₁ := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right j hq.le).trans hj') (show 0<p by omega)
    exact Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hj₀,hj₁⟩)
  by_cases h₁ : p*(p-1)≤(q-1)*t
  · have h₂ : window p^4≤a (p^2) := by
      rw [ha]
      exact (Nat.pow_le_pow_left hw 4).trans
        (Nat.pow_le_pow_right (A211384BoxUpper.pos _ (by omega)) (by omega))
    rcases crossing_cases (by omega) hq hq' ht ht' h₁ hu h₂ h₀ with h₃|h₃
    · exact .inr (.inl ⟨by omega,h₃.2.1⟩)
    left
    have h₄ : a (q*1)^2≤a (p^2) := by simpa using h₃.1.le
    apply deep_budget (by decide : 0<1) hq hq' (by omega) ht ht' h₄ h₀
    intro j hj hj'
    have h₅ := Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hj).1 ht)
    omega
  exact .inr (.inr ⟨by omega,by omega⟩)

#print axioms depth_lcm
#print axioms deep_all
end A211384Wide
