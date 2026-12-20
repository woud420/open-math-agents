import A211384Track22FiniteTieFreeEarly
import A211384Track22OffsetLMertens

/-!
# A simultaneous allowance for all indices up to a logarithmic cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_lcm_limit (w : Nat) : Nat.lcmUpto w≤2^(10*w) := by
  have hv := Chebyshev.psi_le_const_mul_self (show (0:ℝ)≤(w:ℝ) by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hv
  have ht : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  have hl : 1≤2*Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh
    linarith
  have hx := mul_le_mul_of_nonneg_right (by linarith : Real.log 4+4≤10*Real.log 2)
    (by positivity : 0≤(w:ℝ))
  have he : ((Nat.lcmUpto w:Nat):ℝ)≤((2^(10*w):Nat):ℝ) := by
    apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos w) (by positivity)).mp
    push_cast
    rw [Real.log_pow]
    push_cast
    exact le_trans hv (le_trans hx (le_of_eq (by ring)))
  exact_mod_cast he

theorem tie_lcm_dvd (hi : 0< i) (hh : i≤w) : i∣Nat.lcmUpto w := by
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hi,hh⟩)

end A211384Rounding
#print axioms A211384Rounding.tie_lcm_limit
#print axioms A211384Rounding.tie_lcm_dvd
