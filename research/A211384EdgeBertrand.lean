import A211384ChebWeight

/-!
# Effective primes between m and 4m/3

Use the quotient of factorials at scales 90(k+1) and 120k. The
main term of their difference covers ψ(15(k+1)) and both errors for
passing between prime powers and primes when k is at least 25000.
-/

noncomputable section
namespace A211384EdgeBertrand
open Finset Real Chebyshev A211384Cheb
set_option maxHeartbeats 2200000

theorem rate_bound : 27≤rate := by
  have h₃ : log ((2:ℝ)^11) ≤ log ((3:ℝ)^7) := log_le_log (by norm_num) (by norm_num)
  have h₅ : log ((2:ℝ)^16) ≤ log ((5:ℝ)^7) := log_le_log (by norm_num) (by norm_num)
  have h₃₀ : log 30 ≤ log ((2:ℝ)^5) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow,log_pow] at h₃ h₅
  rw [log_pow] at h₃₀
  unfold rate
  norm_num at h₃ h₅ h₃₀
  linarith [log_two_gt_d9]

theorem log_four : log 4 ≤ 14/10 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num
  linarith [log_two_lt_d9]

theorem minor {k x c : ℝ} (hk : 25000≤k) (hx : 1≤x)
    (h : x≤400*k) (hc : 0≤c) (h' : x ≤ c^2*k) :
    log x + 1 ≤ k/100 ∧ 2*√x*log x ≤ 2*c*k/9 := by
  have h₀ : 0<k := by linarith
  have h₁ : 158 ≤ √k := (le_sqrt (by norm_num) h₀.le).mpr (by linarith)
  have hl : log x ≤ √k / 9 := by
    have he : x ≤ (2:ℝ)^24 * (√k/150)^2 := by
      rw [div_pow,sq_sqrt h₀.le]
      linarith
    apply (log_le_log (by linarith) he).trans
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
    norm_num
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (show 0 < √k/150 by positivity)]
  have hb : √x ≤ c*√k := by
    apply (sqrt_le_iff).mpr
    rw [mul_pow,sq_sqrt h₀.le]
    exact ⟨by positivity,h'⟩
  constructor
  · nlinarith [sq_sqrt h₀.le]
  calc
    _ ≤ 2 * (c*√k) * (√k/9) := by gcongr;exact log_nonneg hx
    _ = 2*c*k/9 := by rw [show 2*(c*√k)*(√k/9)=2*c*(√k)^2/9 by ring,sq_sqrt h₀.le]

theorem dense {k : ℕ} (hk : 25000≤k) : θ (90*(k+1):ℕ) < θ (120*k:ℕ) := by
  have hk' : (25000:ℝ) ≤ ↑k := by exact_mod_cast hk
  have h₁ := (weight_error (show 0 < 4*k by omega)).1.trans (cheb (4*k)).1
  have h₂ := (cheb (3*(k+1))).2.trans
    (add_le_add_left (weight_error (show 0 < 3*(k+1) by omega)).2 _)
  have h₃ := psi_le (show (1:ℝ) ≤ ↑(5*(3*(k+1))) by exact_mod_cast (by omega : 1 ≤ 5*(3*(k+1))))
  have h₄ := psi_sub_theta_le (show (1:ℝ) ≤ ↑(30*(4*k)) by exact_mod_cast (by omega : 1 ≤ 30*(4*k)))
  have h₅ := theta_le_psi (↑(30*(3*(k+1)):ℕ))
  have he := minor hk' (x:=120*k) (c:=11) (by linarith) (by linarith) (by norm_num) (by linarith)
  have hf := minor hk' (x:=90*(k+1)) (c:=10) (by linarith) (by linarith) (by norm_num) (by linarith)
  have hg := minor hk' (x:=15*(k+1)) (c:=4) (by linarith) (by linarith) (by norm_num) (by linarith)
  norm_num [← mul_assoc] at h₁ h₂ h₃ h₄ h₅ he hf hg ⊢
  linarith [mul_le_mul_of_nonneg_right rate_bound (show (0:ℝ) ≤ k-3 by linarith),
    mul_le_mul_of_nonneg_right log_four (show (0:ℝ) ≤ 15*(k+1) by positivity)]

theorem between {m : ℕ} (hm : 2250000 ≤ m) :
    ∃ t : ℕ, t.Prime ∧ m < t ∧ 3*t<4*m := by
  let k := m/90
  have hu := dense (show 25000 ≤ k by unfold k;omega)
  by_contra! h
  apply hu.not_ge
  rw [Chebyshev.theta,Chebyshev.theta,Nat.floor_natCast,Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨⟨hl,hr⟩,hp⟩ := mem_filter.mp hi |>.imp_left mem_Ioc.mp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by
      by_contra! hn'
      unfold k at *
      have he : i≠120*(m/90) := by
        intro he
        rcases (Nat.dvd_prime hp).mp (show 2∣i by omega) with h|h <;> omega
      have := h i hp (by omega)
      omega⟩,hp⟩
  · exact fun i _ _ => log_natCast_nonneg _

#print axioms between
end A211384EdgeBertrand
