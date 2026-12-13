import A211384BoxStrict
import A211384BoxFejer

/-!
# Explicit estimates for the reciprocal prime sum

Throughout this file 1 ≤ b < c ≤ 360. The scale K=floor(p^(1/20))
already used in the asymptotic proof will be at least 10^180.
This gives room for 2·10^15 distinct positive frequencies and the
same number of negative ones in the Fejér estimate.
-/

noncomputable section
namespace A211384Effective
open A211384Box A211384Vaughan Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 5000

def Large (p : ℕ) : Prop := (10:ℝ)^180 ≤ scale p

theorem large {p : ℕ} (hp : (10:ℕ)^3600 ≤ p) : Large p := by
  have h₁ : ((p:ℝ)^((20:ℝ)⁻¹))^20 = p := by
    simpa using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α:=ℝ) p) (by decide : 20 ≠ (0:ℕ))
  have h₂ : ((10:ℝ)^180)^20 ≤ ((p:ℝ)^((20:ℝ)⁻¹))^20 := by
    rw [h₁,←pow_mul]
    exact_mod_cast hp
  have h₃ : (10:ℝ)^180 ≤ (p:ℝ)^((20:ℝ)⁻¹) :=
    le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity) h₂
  have h₄ : (10:ℕ)^180 ≤ scale p := by
    unfold scale
    apply Nat.le_floor
    exact_mod_cast h₃
  unfold Large
  exact_mod_cast h₄

theorem Large.one {p : ℕ} (hp : Large p) : 1 ≤ scale p := by
  unfold Large at hp
  exact_mod_cast (le_trans (by norm_num : (1:ℝ) ≤ 10^180) hp)

theorem Large.bound {p : ℕ} (hp : Large p) : (10:ℝ)^180 ≤ p := by
  exact le_trans hp (by exact_mod_cast
    (Nat.le_self_pow (by decide : 20≠0) (scale p)).trans (scale_le p))

theorem Large.size {p : ℕ} (hp : Large p) : 10^50 ≤ p := by
  exact_mod_cast (le_trans (by norm_num : (10:ℝ)^50 ≤ 10^180) hp.bound)

private theorem log_le {K : ℝ} (hk : 1 ≤ K) :
    Real.log K ≤ 80 * K^((80:ℝ)⁻¹) := by
  have h := Real.log_le_rpow_div (by linarith : 0 ≤ K) (by norm_num : 0 < (80:ℝ)⁻¹)
  rwa [div_inv_eq_mul,mul_comm] at h

private theorem price {p : ℕ} {x : ℝ} (hp : Large p)
    (hx : 0 < x) (hu : x ≤ 500*p) : Real.log x ≤ 10^4*(scale p:ℝ)^((80:ℝ)⁻¹)-1 := by
  have hK : (1:ℝ) ≤ scale p := by exact_mod_cast hp.one
  have h₀ := Real.log_le_log hx (hu.trans
    (mul_le_mul_of_nonneg_left (scale_upper hp.one) (by norm_num)))
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity)] at h₀
  push_cast at h₀
  linarith only [h₀,Real.log_two_lt_d9,log_le hK,Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<500),Real.one_le_rpow hK (by norm_num : (0:ℝ)≤80⁻¹)]

theorem loss {p : ℕ} (hp : Large p) {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 360) :
    budget c p ^ 8 / scale p ≤ 1 / 10^130 := by
  have hK := hp.one
  have hp₀ : (1:ℝ) ≤ p := (le_trans (by norm_num : (1:ℝ) ≤ 10^180) hp.bound)
  have hc₀ : 0 < c := by linarith
  have h₁ : (⌊c*p⌋₊:ℝ)+1 ≤ 500*p := by
    linarith only [hp₀,Nat.floor_le (by positivity : (0:ℝ) ≤ c*p),
      mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) p)]
  let y := (scale p:ℝ)^((80:ℝ)⁻¹)
  have h₂ : budget c p ≤ 10^4*y := by
    unfold budget y
    linarith only [price hp (by positivity) h₁]
  have h₃ : y^80 = scale p := by
    simpa [y] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α:=ℝ) (scale p))
      (by decide : 80≠0)
  have h₄ : (10:ℝ)^162 ≤ y^72 := by
    apply le_of_pow_le_pow_left₀ (n:=10) (by decide) (by positivity)
    rw [←pow_mul,←pow_mul,show 72*10=80*9 by decide,pow_mul y,h₃,
       show 162*10=180*9 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hp 9
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₅ := budget_pos c p
  calc
    _ ≤ (10^4*y)^8 * 10^130 := by gcongr
    _ = 10^162*y^8 := by ring
    _ ≤ y^72*y^8 := by gcongr
    _ = _ := by rw [←pow_add,h₃]

private theorem constant {b D : ℝ} (hb : 1 ≤ b) (hc : b ≤ 360)
    (hD : 0 < D) (hu : D ≤ 10^16) :
    reciprocalConstant D * b ≤ 10^69 := by
  have hb₀ : 0 < b := by linarith
  unfold reciprocalConstant
  have hπ := Real.pi_le_four
  apply le_trans (b:=(2*(10:ℝ)^16+2*4*(10^16)^3+(10^16)^3*(1+2*10^16)
    +(10^16)^2+3*10^16)*360) _ (by norm_num)
  gcongr

theorem coefficients {b c : ℝ} {h : ℤ} (hb : 1 ≤ b) (hc : b < c) (hu : c ≤ 360)
    (hh : |h| ≤ 2*10^15) :
    typeIConstant b c h ≤ 10^69 ∧ typeIIConstant b c (max c 1) h ≤ 10^69 := by
  have hb₀ : 0 < b := by linarith
  have hc₀ := hb₀.trans hc
  have hb₁ : b^2 ≤ 360^2 := pow_le_pow_left₀ hb₀.le (hc.le.trans hu) _
  have h₁ : |(h:ℝ)| ≤ 2*10^15 := by exact_mod_cast hh
  have h₂ : |(h:ℝ)| / b^2 ≤ 2*10^15 :=
    (div_le_self (abs_nonneg _) (one_le_pow₀ hb)).trans h₁
  have h₃ : (c+max c 1)/b ≤ 720 := (div_le_self (by positivity) hb).trans
    (by linarith [max_le hu (by norm_num : (1:ℝ)≤360)])
  have h₄ : (c+1)/b ≤ 361 := (div_le_self (by positivity) hb).trans (by linarith)
  exact ⟨constant hb (hc.le.trans hu) (typeID_bounds hb₀ hc h).1 (by unfold typeID;linarith),
    constant hb (hc.le.trans hu) (typeIID_bounds hb₀ hc (le_max_right c 1) h).1
      (by unfold typeIID;linarith)⟩


theorem wave_bound {b c : ℝ} {h : ℤ} {p : ℕ} (hb : 1 ≤ b) (hc : b < c) (hu : c ≤ 360)
    (hp : Large p) (hne : h ≠ 0) (hh : |h| ≤ 2*10^15) :
    ‖wave b c h p Λ‖ ≤ 4/10^27 := by
  let K := scale p
  have hb₀ : 0 < b := by linarith
  have hc₀ := hb₀.trans hc
  have hK : 0 < K := hp.one
  have hpK : K^20 ≤ p := scale_le _
  have hK' : K^2 ≤ ⌊b*p⌋₊ := by
    apply Nat.le_floor
    apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _) hb)
    exact_mod_cast (Nat.pow_le_pow_right hK (by decide : 2≤20)).trans hpK
  have hN := (show 1 ≤ K^2 from pow_pos hK 2).trans (hK'.trans
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg p))))
  have hL : budget c p ^ 8 / K ≤ 1 / 10^130 := loss hp (hb.trans hc.le) hu
  obtain ⟨ha,ha'⟩ := coefficients hb hc hu hh
  have h₂ : typeIConstant b c h * budget c p ^ 2 / K ≤ 1 / 10^27 := by
    rw [mul_div_assoc]
    have hl := (div_le_div_of_nonneg_right (pow_le_pow_right₀ (budget_one c p)
      (by decide : 2 ≤ 8)) (Nat.cast_nonneg (α:=ℝ) K)).trans hL
    exact (mul_le_mul ha hl (by positivity) (by positivity)).trans (by norm_num)
  have h₃ := (log_bound hb₀ hc hne hK hpK).trans h₂
  have h₄ := (pair_bound hb₀ hc hne hK hpK).trans h₂
  have bound (δ : ℕ) (f g : ℕ → ℝ) (h₁ : moment ⌊c*p⌋₊ f ≤ budget c p ^ 4)
      (h₂ : moment ⌊c*p⌋₊ g ≤ budget c p ^ 4) :
      ‖triangle b c h p K δ f g‖ ≤ 1/10^27 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (triangle_bound hb₀ hc hne hK hpK δ h₁ h₂).trans
    have hnonneg := typeIIConstant_nonneg hb₀ hc (le_max_right c 1) h
    apply le_trans (b:=2*360*(360+2*10^69)*(1/10^130)) _ (by norm_num)
    gcongr
  have h₅ := bound 0 _ _ (longMu_budget (K^2) hN) (high_budget (K^2) hN)
  have h₆ := bound 1 _ _ (high_budget (K^2) hN) (longMu_budget (K^2) hN)
  rw [wave_split _ _ hK',wave_mul,wave_mul,wave_mul,long_split]
  refine ((norm_add_le ..).trans (add_le_add (norm_sub_le ..) (norm_add_le ..))).trans ?_
  linarith only [h₃,h₄,h₅,h₆]

theorem theta_gap {x : ℝ} (hx : 10^180 ≤ x) :
    Real.log (x+2) + 2 * Real.sqrt x * Real.log x ≤ x / 10^30 := by
  have h₀ : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 10^180).trans hx
  have hx₀ : 0 < x := by linarith
  let y := x^((4:ℝ)⁻¹)
  have hy : y^4 = x := by
    simpa [y] using Real.rpow_inv_natCast_pow hx₀.le (by decide : 4≠0)
  have hy₀ : 10^45 ≤ y := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by unfold y; positivity)
    rw [hy,←pow_mul]
    exact hx
  have ht : Real.log x ≤ 4*y := by
    have h := Real.log_le_rpow_div hx₀.le (by norm_num : 0 < (4:ℝ)⁻¹)
    rwa [div_inv_eq_mul,mul_comm] at h
  have hl := Real.log_le_log (by positivity : 0 < x+2) (by linarith : x+2 ≤ 3*x)
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hl
  have hr : Real.sqrt x = y^2 := by rw [←hy,show y^4=(y^2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  rw [hr]
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*y^2 by positivity)
  have hy₁ : 1 ≤ y := (by norm_num : (1:ℝ) ≤ 10^45).trans hy₀
  have hs := mul_le_mul_of_nonneg_right hy₀ (show 0 ≤ y^3 by unfold y; positivity)
  linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ)),ht,he,
    le_self_pow₀ hy₁ (by decide : 3≠0),hy₁,hs,hy]


theorem mass_eq {b c : ℝ} (hc : b < c) (p : ℕ) :
    W b c p = (Chebyshev.theta (c*p)-Chebyshev.theta (b*p))/p := by
  have hle := Nat.primesLE_mono (Nat.floor_mono
    (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) p)))
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,
    ← sum_sdiff hle,add_sub_cancel_right,sum_div]
  rfl

theorem prime_bound {b c : ℝ} {h : ℤ} {p : ℕ} (hb : 1 ≤ b) (hc : b < c) (hu : c ≤ 360)
    (hp : Large p) (hne : h ≠ 0) (hh : |h| ≤ 2*10^15) :
    ‖primeSum b c p h‖ ≤ 1/10^26 := by
  have h₀ := error hc h p
  change ‖wave b c h p Λ - primeSum b c p h‖ ≤ _ - W b c p at h₀
  rw [mass_eq hc, ← sub_div] at h₀
  have hp₀ : (0:ℝ)<p := lt_of_lt_of_le (by norm_num) hp.bound
  have hx := hp.bound.trans (le_mul_of_one_le_left hp₀.le (hb.trans hc.le))
  have hx' := (by norm_num : (1:ℝ) ≤ 10^180).trans hx
  have h₁ : ‖wave b c h p Λ - primeSum b c p h‖ ≤ 360/10^30 := by
    refine h₀.trans ((div_le_iff₀ hp₀).mpr ?_)
    linarith only [Chebyshev.theta_le_psi (b*p),Chebyshev.psi_sub_theta_le hx',
      theta_gap hx, Real.log_nonneg (by linarith : 1 ≤ c*p+2),mul_le_mul_of_nonneg_right hu hp₀.le]
  rw [← sub_sub_cancel (wave b c h p Λ) (primeSum b c p h)]
  exact (norm_sub_le ..).trans ((add_le_add (wave_bound hb hc hu hp hne hh) h₁).trans (by norm_num))

theorem band_hit {b c x : ℝ} {p : ℕ} (hb : 1 ≤ b) (hc : b < c) (hu : c ≤ 360)
    (hp : Large p) (hw : 1/10^6 ≤ W b c p) (hx : 1/10^7 < x) (hx' : x + 1/10^7 < 1) :
    ∃ t ∈ primes b c p, x-1/10^7 < frac p t ∧ frac p t < x+1/10^7 := by
  have H := hit_finite (a:=x) (b:=b) (c:=c) (r:=1/10^7) (q:=1)
    (A:=2*10^15) (N:=2*10^15) (p:=p) (B:=1/10^26) (by linarith)
    (le_refl _) (by norm_num) hx hx' (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ((by norm_num : 4*((2*10^15:ℕ):ℝ)*(1/10^26)<1/10^6).trans_le hw)
    (fun h hne hh => prime_bound hb hc hu hp hne (by exact_mod_cast hh))
  simpa only [div_one] using H

end A211384Effective

#print axioms A211384Effective.band_hit
