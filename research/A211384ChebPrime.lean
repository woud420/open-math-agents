import A211384ChebWeight

/-!
# A prime between n and 3n/2 with an explicit threshold
-/

noncomputable section
namespace A211384Cheb
open Real Chebyshev Finset
set_option maxHeartbeats 2200000

private theorem minor {m : ℝ} (hm : 1000000 ≤ m) {x : ℝ} (hx : 1 ≤ x) (h : x ≤ 300*m) :
    log x + 1 ≤ m ∧ 2 * √x * log x ≤ 4*m := by
  have h₀ : 0 < m := by linarith
  have h₁ : 1000 ≤ √m := (le_sqrt (by norm_num) h₀.le).mpr (by linarith)
  have hl : log x ≤ √m / 10 := by
    have he : x ≤ (2:ℝ)^30 * (√m/1000)^2 := by
      rw [div_pow,Real.sq_sqrt h₀.le]
      linarith
    apply (log_le_log (by linarith) he).trans
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
    norm_num
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (show 0 < √m/1000 by positivity)]
  have hb : √x ≤ 20*√m := by
    apply (sqrt_le_iff).mpr
    rw [mul_pow,sq_sqrt h₀.le]
    constructor <;> first | positivity | linarith
  constructor
  · nlinarith [sq_sqrt h₀.le]
  calc
    _ ≤ 2 * (20*√m) * (√m/10) := by gcongr; exact log_nonneg hx
    _ = 4*m := by nlinarith [sq_sqrt h₀.le]

theorem dense {m : ℕ} (hm : 1000000 ≤ m) : θ (210*m:ℕ) < θ (300*m:ℕ) := by
  have hm' : (1000000:ℝ) ≤ ↑m := by exact_mod_cast hm
  have h₁ := (weight_error (show 0 < 10*m by omega)).1.trans (cheb (10*m)).1
  have h₂ := (cheb (7*m)).2.trans
    (add_le_add_left (weight_error (show 0 < 7*m by omega)).2 _)
  have h₃ := psi_le (show (1:ℝ) ≤ ↑(5*(7*m)) by exact_mod_cast (by omega : 1 ≤ 5*(7*m)))
  have h₄ := psi_sub_theta_le (show (1:ℝ) ≤ ↑(30*(10*m)) by exact_mod_cast (by omega : 1 ≤ 30*(10*m)))
  have h₅ := theta_le_psi (↑(30*(7*m):ℕ))
  have he := minor hm' (x:=300*m) (by linarith) le_rfl
  have hf := minor hm' (x:=210*m) (by linarith) (by linarith)
  have hg := minor hm' (x:=35*m) (by linarith) (by linarith)
  have h₆ : log 4 ≤ 14/10 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  norm_num [← mul_assoc] at h₁ h₂ h₃ h₄ h₅ he hf hg ⊢
  linarith [mul_le_mul_of_nonneg_right rate_lower (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right h₆ (Nat.cast_nonneg (α:=ℝ) m)]

theorem between {n : ℕ} (hn : 210000000 ≤ n) :
    ∃ t : ℕ, t.Prime ∧ n < t ∧ 2*t < 3*n := by
  let m := n/210 + 1
  have hu := dense (show 1000000 ≤ m by unfold m; omega)
  by_contra! h
  apply hu.not_ge
  rw [Chebyshev.theta,Chebyshev.theta,Nat.floor_natCast,Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨⟨hl,hr⟩,hp⟩ := mem_filter.mp hi |>.imp_left mem_Ioc.mp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by
      by_contra! hn'
      unfold m at *
      have := h i hp (by omega)
      omega⟩,hp⟩
  · exact fun i _ _ => log_natCast_nonneg _
end A211384Cheb
