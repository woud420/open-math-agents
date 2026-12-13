import A211384TightCheb
import A211384TightWave
import A211384TightKernel

/-!
# Effective prime hits on short subintervals of a Chebyshev band

The cutoff is the largest integer K with 10¹¹K⁶ ≤ p. For p≥10⁹⁶
it is at least 14·10¹³. The real frequency shift centers each arc at a
prescribed remainder uniformly over the whole band.
-/

noncomputable section
namespace A211384Tight
open A211384Box A211384Effective A211384Vaughan Finset
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 700

variable {p K t : ℕ} {b c x : ℝ}

def Large (p : ℕ) := (10:ℝ)^96 ≤ p

theorem Large.bound (hp : Large p) : (10:ℝ)^69 ≤ p :=
  (by norm_num : (10:ℝ)^69 ≤ 10^96).trans hp

theorem Large.size (hp : Large p) : 10000 ≤ p :=
  by exact_mod_cast (show (10000:ℝ) ≤ p from (by norm_num : (10000:ℝ) ≤ 10^69).trans hp.bound)

theorem Large.pos (hp : Large p) : (0:ℝ)<p := lt_of_lt_of_le (by norm_num) hp.bound

private theorem choose (hp : Large p) (hc : c ≤ 12) :
    ∃ K : ℕ, 10^14 ≤ K ∧ 10^11*K^6 ≤ p ∧ budget c p ^ 4 / K ≤ 21/10^6 ∧
      budget c p^2 / K ≤ 4/10^10 := by
  let y := ((p:ℝ)/10^11)^((6:ℝ)⁻¹)
  have hy : y^6 = p/(10:ℝ)^11 := by
    simpa [y] using Real.rpow_inv_natCast_pow
      (by positivity : 0 ≤ (p:ℝ)/10^11) (by decide : 6 ≠ (0:ℕ))
  have hy₀ : (14*(10:ℝ)^13) ≤ y := by
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by unfold y;positivity)
    rw [hy,le_div_iff₀ (by positivity)]
    exact (by norm_num : (14*(10:ℝ)^13)^6*10^11 ≤ 10^96).trans hp
  let K := ⌊y⌋₊
  have hK : (14*10^13) ≤ K := Nat.le_floor (by exact_mod_cast hy₀)
  have hK' : (14*(10:ℝ)^13) ≤ K := by exact_mod_cast hK
  have hy' : (K:ℝ) ≤ y := Nat.floor_le (lt_of_lt_of_le (by norm_num) hy₀).le
  have hl : (10:ℝ)^11 * K^6 ≤ p := by
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hy' 6
    rw [hy,le_div_iff₀ (by positivity),mul_comm] at hu
    exact hu
  refine ⟨K,by omega,by exact_mod_cast hl,?_⟩
  let z := ((K:ℝ)/(14*10^13))^((4:ℝ)⁻¹)
  have hz : z^4 = K/(14*(10:ℝ)^13) := by
    simpa [z] using Real.rpow_inv_natCast_pow
      (by positivity : 0 ≤ (K:ℝ)/(14*10^13)) (by decide : 4 ≠ (0:ℕ))
  have hz₁ : 1≤z := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ (by positivity),one_mul]
    exact hK'
  have hz₀ : 0<z := by linarith
  have h₁ : (p:ℝ) ≤ 10^11*(2*(K:ℝ))^6 := by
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
  rw [show (K:ℝ)=(14*10^13)*z^4 by rw [hz,mul_div_cancel₀ _ (by positivity)],
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow] at h₃
  push_cast at h₃
  have h₄ : budget c p ≤ 232*z := by
    unfold budget
    rw [Real.log_ten_eq] at h₃
    linarith only [h₃,hz₁,Real.log_le_sub_one_of_pos hz₀,Real.log_two_lt_d9,
      Real.log_five_lt_d9,show Real.log 14 ≤ 3 by
        have h := Real.log_le_log (by norm_num : (0:ℝ)<14) (by norm_num : (14:ℝ)≤2^4)
        rw [Real.log_pow] at h;push_cast at h;linarith [Real.log_two_lt_d9],
      show Real.log 13 ≤ 3 by
        have h := Real.log_le_log (by norm_num : (0:ℝ)<13) (by norm_num : (13:ℝ)≤2^4)
        rw [Real.log_pow] at h;push_cast at h;linarith [Real.log_two_lt_d9]]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (budget_pos c p).le h₄ 4) (by positivity))
    rw [mul_pow,hz]
    linarith only [Nat.cast_nonneg (α:=ℝ) K]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (budget_pos c p).le h₄ 2) (by positivity))
  rw [mul_pow]
  have h₅ := pow_le_pow_right₀ hz₁ (by decide : 2≤4)
  rw [hz] at h₅
  linarith only [h₅,Nat.cast_nonneg (α:=ℝ) K]

private theorem prime_bound {h : ℝ} (hb : 32/25 ≤ b) (hu : b ≤ 16/5)
    (hp : Large p) (hne : 9/10 ≤ |h|) (hh : |h| ≤ 250) :
    ‖∑ t ∈ primes b (5*b/4) p, (weight p t:ℂ)*E (h*phase p t)‖ ≤ 23*b/10^5 := by
  let c := 5*b/4
  have hc : b<c := by unfold c;linarith
  have hu' : c≤5 := by unfold c;linarith
  obtain ⟨K,hK,hK',hl⟩ := choose hp (by linarith : c≤12)
  have h₀ := error hc h p
  change ‖wave b c h p ArithmeticFunction.vonMangoldt - _‖ ≤ _ - W b c p at h₀
  rw [mass_eq hc,←sub_div] at h₀
  have hp₀ := hp.pos
  have hx : (10:ℝ)^64 ≤ c*p :=
    (by norm_num : (10:ℝ)^64 ≤ 10^69).trans
      (hp.bound.trans (le_mul_of_one_le_left hp₀.le (by linarith)))
  have hx' := (by norm_num : (1:ℝ) ≤ 10^64).trans hx
  have h₁ := h₀.trans (c:=5/10^12) (by
    rw [div_le_iff₀ hp₀]
    linarith only [Chebyshev.theta_le_psi (b*p),Chebyshev.psi_sub_theta_le hx',
      Cheb.theta_error hx,Real.log_nonneg (by linarith : 1≤c*p+2),
      mul_le_mul_of_nonneg_right hu' hp₀.le])
  have A : Parameters b c p K h := ⟨hb,hu',hu,le_rfl,hc,hK,hK',hne,hh⟩
  have h₂ : 215 ≤ budget c p := by
    have hi := Real.log_le_log (by positivity : (0:ℝ)<10^96)
      (((show (10:ℝ)^96≤p from hp).trans (le_mul_of_one_le_left hp₀.le (by linarith : 1≤c))).trans (Nat.lt_floor_add_one _).le)
    rw [Real.log_pow,Real.log_ten_eq] at hi
    push_cast at hi
    unfold budget
    linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]
  have hw := wave_small A h₂ hl.1 hl.2
  generalize wave b c h p ArithmeticFunction.vonMangoldt = Z at hw h₁
  rw [← sub_sub_cancel Z (∑ t ∈ primes b (5*b/4) p, (weight p t:ℂ)*E (h*phase p t))]
  exact (norm_sub_le ..).trans ((add_le_add hw h₁).trans (by linarith))

theorem hit (hp : Large p) (hb : 32/25 ≤ b) (hu : b ≤ 16/5)
    (hx : 1/48 ≤ x) (hx' : x ≤ 1) :
    ∃ t : ℕ, t.Prime ∧ b*p<t ∧ (t:ℝ)≤5*b/4*p ∧
      |(p^2%t:ℕ) - x*p| < (t:ℝ)/200 := by
  let δ := 1-x/p
  have hp₀ := hp.pos
  have hδ : 9/10≤δ := by
    unfold δ
    rw [le_sub_iff_add_le,←le_sub_iff_add_le',div_le_iff₀ hp₀]
    linarith [hp.bound]
  have hδ' : δ≤1 := sub_le_self _ (div_nonneg (by linarith) hp₀.le)
  have hB := Cheb.broad (by linarith : 1≤b) hp.bound
  have hhit := Kernel.hit (δ:=δ) (by linarith : 0<b)
    ((by linarith : b/14≤b/14).trans hB)
    (fun h hne hh => prime_bound hb hu hp (by
      have hi : (1:ℝ)≤|(h:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|h| by
        have := abs_pos.mpr hne;omega)
      rw [abs_mul,abs_of_pos (by linarith : 0<δ)]
      exact hδ.trans (le_mul_of_one_le_left (by linarith) hi)) (by
      rw [abs_mul,abs_of_pos (by linarith : 0<δ)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hδ').trans
        (by exact_mod_cast (show |h|≤250 by omega))))
  obtain ⟨t,ht,he⟩ := hhit
  obtain ⟨hpr,h₁,h₂⟩ := prime_mem (by linarith) ht
  have ht₀ : (0:ℝ)<t := by exact_mod_cast hpr.pos
  let k := round (δ*phase p t)
  have he' : |(p:ℝ)^2-x*p-k*t| < (t:ℝ)/200 := by
    have h := mul_lt_mul_of_pos_right he ht₀
    rw [←abs_of_pos ht₀,←abs_mul] at h
    rw [abs_of_pos ht₀] at h
    convert h using 1
    · congr 1
      change _ = (δ*phase p t-k)*t
      unfold δ phase
      field_simp
    ring
  have h₃ : (t:ℝ)/200 < x*p := by
    linarith only [h₂,h₁,mul_le_mul_of_nonneg_right hu hp₀.le,
      mul_le_mul_of_nonneg_right hx hp₀.le,hp₀]
  have h₄ : x*p + (t:ℝ)/200 < t := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hb hp₀.le,
      mul_le_mul_of_nonneg_right hx' hp₀.le,hp₀]
  obtain ⟨he₁,he₂⟩ := abs_lt.mp he'
  have hf : (p:ℝ)^2 = (p^2%t:ℕ)+(p^2/t:ℕ)*(t:ℝ) :=
    by exact_mod_cast (Nat.mod_add_div' (p^2) t).symm
  have hk : k = ↑(p^2/t) := by
    have hr' : (↑(p^2%t:ℕ):ℝ) < t := by exact_mod_cast Nat.mod_lt _ hpr.pos
    have hr := Nat.cast_nonneg (α:=ℝ) (p^2%t)
    rcases lt_trichotomy k ↑(p^2/t) with h|h|h
    · have hu : (k:ℝ)+1 ≤ (p^2/t:ℕ) := by
        have h' := (Int.cast_le (R:=ℝ)).mpr (show k+1 ≤ ↑(p^2/t) by omega)
        push_cast at h'
        exact h'
      linarith only [mul_le_mul_of_nonneg_right hu ht₀.le,he₂,h₄,hf,hr]
    · exact h
    have hu : (↑(p^2/t:ℕ):ℝ)+1 ≤ k := by
      have h' := (Int.cast_le (R:=ℝ)).mpr (show ↑(p^2/t)+1≤k by omega)
      push_cast at h'
      exact h'
    linarith only [mul_le_mul_of_nonneg_right hu ht₀.le,he₁,h₃,hf,hr']
  rw [hk,Int.cast_natCast,hf] at he'
  exact ⟨t,hpr,h₁,h₂,by convert he' using 2;ring⟩

end A211384Tight
