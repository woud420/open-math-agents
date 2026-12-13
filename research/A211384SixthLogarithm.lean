import A211384SixthRatio

/-!
# Logarithmic approximation of a split ratio

At the critical height the replacement of log(E/W) by 2/H costs
at most 4/H³+2/X. We need the cubic error since a quadratic one
would match the radical bound.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000

private theorem log_one {x : ℝ} (hx : 0<x) (hu : x≤1/2) :
    |Real.log (1+x) - Real.log (1-x) - 2*x| ≤ 4*x^3 := by
  have hv : x<1 := by linarith
  have h₁ := Real.abs_log_sub_add_sum_range_le
    (show |x|<1 by rw [abs_of_pos hx];exact hv) 2
  have h₂ := Real.abs_log_sub_add_sum_range_le
    (show |-x|<1 by rw [abs_neg,abs_of_pos hx];exact hv) 2
  norm_num [Finset.sum_range_succ,abs_of_pos hx] at h₁ h₂
  have h₃ : x^3/(1-x) ≤ 2*x^3 := by
    apply (div_le_iff₀ (by linarith : 0<1-x)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0≤x^3)]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

private theorem log_peak {H : ℕ} (hh : 1<H) :
    |L (H+1)-L (H-1)-2/(H:ℝ)| ≤ 4/(H:ℝ)^3 := by
  have h : 2≤(H:ℝ) := by exact_mod_cast hh
  have hp : 0<(H:ℝ) := by linarith
  have hg : 0<(H:ℝ)-1 := by linarith
  have h₁ := log_one (by positivity : 0<1/(H:ℝ))
    (by exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h))
  rw [show 1+1/(H:ℝ)=(H+1)/(H:ℝ) by field_simp,
    show 1-1/(H:ℝ)=(H-1:ℝ)/(H:ℝ) by field_simp,
    Real.log_div (by positivity) hp.ne',Real.log_div hg.ne' hp.ne',
    sub_sub_sub_cancel_right,div_pow,one_pow,←mul_div_assoc,←mul_div_assoc,
    mul_one,mul_one] at h₁
  unfold L
  rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
  exact h₁

theorem log_error {x y : ℕ} (hx : 0<x) (hy : x≤y) :
    (y:ℝ)-x ≤ y*(L y-L x) := by
  have h₀ : 0<(x:ℝ) := by positivity
  have h₁ : 0<(y:ℝ) := by exact_mod_cast hx.trans_le hy
  have h₂ := Real.log_le_sub_one_of_pos (show 0<(x:ℝ)/y by positivity)
  rw [Real.log_div h₀.ne' h₁.ne'] at h₂
  have h₃ := (le_div_iff₀ h₁).mp (show Real.log x-Real.log y+1 ≤ (x:ℝ)/y by linarith)
  unfold L
  nlinarith only [h₃]

private theorem log_raw {H X : ℕ} (hh : 1<H) (hx : 1<X) :
    |L ((X-1)*H+1)-L (X*H+1)| ≤ 2/(X:ℝ) := by
  let U := (X-1)*H+1
  let V := X*H+1
  have hv : V=U+H := by
    unfold V U
    nlinarith only [congrArg (·*H) (Nat.sub_add_cancel (by omega : 1≤X))]
  have h₀ : 0<(U:ℝ) := by exact_mod_cast Nat.succ_pos _
  have h₁ : 0<(V:ℝ) := by exact_mod_cast Nat.succ_pos _
  have h₂ : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have h₃ : (X:ℝ)*H ≤ 2*U := by
    exact_mod_cast (show X*H ≤ 2*U by
      unfold U
      nlinarith only [Nat.mul_le_mul_right H (show X≤2*(X-1) by omega)])
  have h₄ : (V:ℝ)=U+(H:ℝ) := by exact_mod_cast hv
  have h₅ := Real.log_le_sub_one_of_pos (show 0<(V:ℝ)/U by positivity)
  rw [Real.log_div h₁.ne' h₀.ne'] at h₅
  have h₆ := lmono (show 0<U from Nat.succ_pos _) (show U≤V by omega)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₆)]
  apply h₅.trans
  rw [h₄]
  field_simp
  nlinarith only [h₃]

variable {H X D A B c f : ℕ}

theorem log_ratio (p : Twisted H X D A B c f) :
    |L (A*c^6)-L (B*f^6)-2/(H:ℝ)| ≤ 4/(H:ℝ)^3+2/(X:ℝ) := by
  have h₁ := congrArg L p.hu
  have h₂ := congrArg L p.hv
  have hh := p.hh
  rw [lmul p.hd (Nat.succ_pos _),lmul (show 0<H-1 by omega) p.factors.1] at h₁
  rw [lmul p.hd (Nat.succ_pos _),lmul (Nat.succ_pos _) p.factors.2] at h₂
  rw [show L (A*c^6)-L (B*f^6)-2/(H:ℝ)=
    (L (H+1)-L (H-1)-2/(H:ℝ))+(L ((X-1)*H+1)-L (X*H+1)) by linarith only [h₁,h₂]]
  exact (abs_add_le _ _).trans (add_le_add (log_peak hh) (log_raw hh p.pos.1))

end A211384ABC.Twisted
