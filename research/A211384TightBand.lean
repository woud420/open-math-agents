import A211384TightCheb
import A211384TightWave

/-!
# Effective prime hits on short subintervals of a Chebyshev band

The cutoff is the largest integer K with 10²⁶K⁶ ≤ p. For
p≥10³²⁶ it is at least 10⁵⁰. The normalized weighted prime sum
is at most 5/10¹⁰ for frequencies up to 10⁶.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Effective A211384Vaughan Finset
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 700

variable {p K t : ℕ} {b c x : ℝ}

def Large (p : ℕ) := (10:ℝ)^326 ≤ p

theorem Large.bound (hp : Large p) : (10:ℝ)^185 ≤ p :=
  (by norm_num : (10:ℝ)^185 ≤ 10^326).trans hp

theorem Large.size (hp : Large p) : 10000 ≤ p :=
  by exact_mod_cast (show (10000:ℝ) ≤ p from (by norm_num : (10000:ℝ) ≤ 10^185).trans hp.bound)

theorem Large.pos (hp : Large p) : (0:ℝ)<p := lt_of_lt_of_le (by norm_num) hp.bound

private theorem choose (hp : Large p) (hc : c ≤ 12) :
    ∃ K : ℕ, 0 < K ∧ 10^26*K^6 ≤ p ∧ budget c p ^ 8 / K ≤ 1/(10:ℝ)^26 := by
  let y := ((p:ℝ)/10^26)^((6:ℝ)⁻¹)
  have hy : y^6 = p/(10:ℝ)^26 := by
    simpa [y] using Real.rpow_inv_natCast_pow
      (by positivity : 0 ≤ (p:ℝ)/10^26) (by decide : 6 ≠ (0:ℕ))
  have hy₀ : (10:ℝ)^50 ≤ y := by
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by unfold y;positivity)
    rw [hy,le_div_iff₀ (by positivity),←pow_mul,←pow_add]
    exact hp
  let K := ⌊y⌋₊
  have hK : 10^50 ≤ K := Nat.le_floor (by exact_mod_cast hy₀)
  have hK' : (10:ℝ)^50 ≤ K := by exact_mod_cast hK
  have hK₀ : 0<K := by omega
  have hy' : (K:ℝ) ≤ y := Nat.floor_le (lt_of_lt_of_le (by norm_num) hy₀).le
  have hl : (10:ℝ)^26 * K^6 ≤ p := by
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hy' 6
    rw [hy,le_div_iff₀ (by positivity),mul_comm] at hu
    exact hu
  refine ⟨K,hK₀,by exact_mod_cast hl,?_⟩
  let z := ((K:ℝ)/10^50)^((8:ℝ)⁻¹)
  have hz : z^8 = K/(10:ℝ)^50 := by
    simpa [z] using Real.rpow_inv_natCast_pow
      (by positivity : 0 ≤ (K:ℝ)/10^50) (by decide : 8 ≠ (0:ℕ))
  have hz₁ : 1≤z := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ (by positivity),one_mul]
    exact hK'
  have hz₀ : 0<z := by linarith
  have h₁ : (p:ℝ) ≤ 10^26*(2*(K:ℝ))^6 := by
    rw [←div_le_iff₀' (by positivity),←hy]
    exact pow_le_pow_left₀ (by unfold y;positivity)
      (by linarith [show y<(K:ℝ)+1 from Nat.lt_floor_add_one _]) 6
  have h₂ : (⌊c*p⌋₊:ℝ)+1 ≤ 13*(p:ℝ) := by
    by_cases h : c≤0
    · rw [Nat.floor_eq_zero.mpr (show c*p<1 from lt_of_le_of_lt
        (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)) zero_lt_one),Nat.cast_zero]
      linarith [hp.bound]
    linarith [Nat.floor_le (mul_nonneg (not_le.mp h).le (Nat.cast_nonneg p)),
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) p),hp.bound]
  have h₃ := Real.log_le_log (by positivity) (h₂.trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
  rw [show (K:ℝ)=10^50*z^8 by rw [hz,mul_div_cancel₀ _ (by positivity)],
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h₃
  push_cast at h₃
  have h₄ : budget c p ≤ 1000*z := by
    unfold budget
    rw [Real.log_ten_eq] at h₃
    linarith only [h₃,hz₁,Real.log_le_sub_one_of_pos hz₀,Real.log_two_lt_d9,
      Real.log_five_lt_d9,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (budget_pos c p).le h₄ 8) (by positivity))
  rw [mul_pow,hz]
  exact le_of_eq (by ring)

private theorem prime_bound {h : ℤ} (hb : 1 ≤ b) (hc : b < c) (hu : c ≤ 12)
    (hp : Large p) (hne : h ≠ 0) (hh : |h| ≤ 1000000) :
    ‖primeSum b c p h‖ ≤ 5/10^10 := by
  obtain ⟨K,hK,hK',hl⟩ := choose hp hu
  have h₀ := error hc h p
  change ‖wave b c h p ArithmeticFunction.vonMangoldt - primeSum b c p h‖ ≤ _ - W b c p at h₀
  rw [mass_eq hc,←sub_div] at h₀
  have hp₀ := hp.pos
  have hx : (10:ℝ)^180 ≤ c*p :=
    (by norm_num : (10:ℝ)^180 ≤ 10^185).trans
      (hp.bound.trans (le_mul_of_one_le_left hp₀.le (hb.trans hc.le)))
  have hx' := (by norm_num : (1:ℝ) ≤ 10^180).trans hx
  have h₁ : ‖wave b c h p ArithmeticFunction.vonMangoldt - primeSum b c p h‖ ≤ 12/10^30 := by
    refine h₀.trans ((div_le_iff₀ hp₀).mpr ?_)
    linarith only [Chebyshev.theta_le_psi (b*p),Chebyshev.psi_sub_theta_le hx',
      theta_gap hx,Real.log_nonneg (by linarith : 1≤c*p+2),mul_le_mul_of_nonneg_right hu hp₀.le]
  have A : Parameters b c p K h := ⟨hb,hu,hc,hK,hK',
    by exact_mod_cast (show 1≤|h| by have := abs_pos.mpr hne;omega),by exact_mod_cast hh⟩
  rw [← sub_sub_cancel (wave b c h p ArithmeticFunction.vonMangoldt) (primeSum b c p h)]
  exact (norm_sub_le ..).trans ((add_le_add (wave_small A hl) h₁).trans (by norm_num))


/-- The factor 4 in `E_separation` improves the required frequency count. -/
theorem hit (hb : 1 ≤ b) (hc : b<c) (hu : c≤12)
    (hp : Large p) (hw : 1/250 ≤ W b c p) (hx : 1/1000 < x) (hx' : x+1/1000 < 1) :
    ∃ t∈primes b c p, x-1/1000 < frac p t ∧ frac p t < x+1/1000 := by
  by_contra! hmiss
  have hb₀ : 0<b := by linarith
  have hi : kernelSum b c x 1000000 p ≤ 250000 * W b c p := by
    unfold kernelSum W
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    have ht' := (prime_mem hb₀ ht).1
    have ht₀ : (0:ℝ)<t := by exact_mod_cast ht'.pos
    have hw₀ : 0 ≤ weight p t :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast ht'.one_le)) (Nat.cast_nonneg p)
    have hf : frac p t ∈ Set.Icc (0:ℝ) 1 := by
      unfold frac
      exact ⟨by positivity,le_of_lt ((div_lt_one ht₀).mpr (by exact_mod_cast Nat.mod_lt _ ht'.pos))⟩
    let m := round (frac p t - x)
    have hd : 1/1000 ≤ |frac p t-x-m| := by
      rcases lt_trichotomy m 0 with hm|hm|hm
      · have hm' : (m:ℝ) ≤ -1 := by exact_mod_cast (show m≤-1 by omega)
        exact le_trans (by linarith [hf.1]) (le_abs_self _)
      · rw [hm,Int.cast_zero,sub_zero]
        apply le_of_not_gt
        intro he
        obtain ⟨h₁,h₂⟩ := abs_lt.mp he
        have := hmiss t ht (by linarith)
        linarith
      have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1≤m by omega)
      exact le_trans (by linarith [hf.2]) (neg_le_abs _)
    have hd' : 1/250 ≤ ‖E (frac p t-x)-1‖ := by
      exact le_trans (by change 1/250 ≤ 4*|frac p t-x-m|;linarith) (E_separation _)
    rw [mul_comm (250000:ℝ)]
    exact mul_le_mul_of_nonneg_left ((tail_bound (by norm_num) hd' _).trans (by norm_num)) hw₀
  have he := (abs_le.mp (kernel_error (a:=x) (N:=1000000) (p:=p)
    (b:=b) (c:=c) hb₀ (by norm_num : (0:ℝ)≤5/10^10)
    (fun h hne hh => prime_bound hb hc hu hp hne (by exact_mod_cast hh)))).1
  push_cast at he
  linarith

theorem first (hp : Large p) :
    ∃ t : ℕ, t.Prime ∧ 4*p ≤ 3*t ∧ 3*t ≤ 5*p ∧
      6*p^2 ≤ 100*(p^2%t)*t ∧ 100*(p^2%t)*t ≤ 10*p^2 := by
  have hw := Cheb.broad (by norm_num : 1≤(4:ℝ)/3) hp.bound
  obtain ⟨t,ht,hl,hu⟩ := hit (x:=35/1000) (by norm_num : 1≤(4:ℝ)/3)
    (by norm_num : (4:ℝ)/3 < 5*(4/3)/4) (by norm_num) hp
    ((by norm_num : (1:ℝ)/250 ≤ (4/3)/50).trans hw) (by norm_num) (by norm_num)
  obtain ⟨hpr,h₀,h₁⟩ := prime_mem (by norm_num) ht
  have ht₀ : (0:ℝ)<t := by exact_mod_cast hpr.pos
  unfold frac at hl hu
  rw [lt_div_iff₀ ht₀] at hl
  rw [div_lt_iff₀ ht₀] at hu
  have hp₀ := hp.pos
  refine ⟨t,hpr,?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith : (4:ℝ)*p ≤ 3*t)
  · exact_mod_cast (by linarith : (3:ℝ)*t ≤ 5*p)
  · have h₂ := pow_le_pow_left₀ (by positivity) h₀.le 2
    exact_mod_cast (by nlinarith only [h₂,mul_le_mul_of_nonneg_right hl.le ht₀.le,
                          sq_nonneg (p:ℝ)] : (6:ℝ)*p^2 ≤ 100*(p^2%t:ℕ)*t)
  · have h₂ := pow_le_pow_left₀ ht₀.le h₁ 2
    exact_mod_cast (by linarith only [h₂,mul_le_mul_of_nonneg_right hu.le ht₀.le] :
      (100:ℝ)*(p^2%t:ℕ)*t ≤ 10*p^2)

end A211384Tight
