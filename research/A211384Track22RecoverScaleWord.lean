import A211384Track22RecoverScaleLog

/-!
# Approximating arbitrary ratios by products of doubling and tripling steps
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Real

def scaleLength (k : ℕ) := 2^(650*(k+3))

structure ScaleWord (k : ℕ) (r : ℝ) : Prop where
  lower : 1 ≤ r
  upper : r ≤ 6
  word : ∃ E F i j : ℕ, ((E=2 ∧ F=3) ∨ (E=3 ∧ F=2)) ∧
    i+j ≤ scaleLength k ∧ Real.log r = i*Real.log E-j*Real.log F

theorem step_size {ν ρ : ℝ} (hk : 8 ≤ k)
    (hv : 1/2^(640*(k+3)) ≤ ν) (hv' : ν ≤ 1/2^k)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 2) :
    ∃ m : ℕ, m ≤ 2^(640*(k+3)) ∧ ρ ≤ exp (m*ν) ∧ exp (m*ν) ≤ ρ+4/2^k := by
  have hh : 0 < ν := lt_of_lt_of_le (by positivity) hv
  have hp : 0 < ρ := by linarith
  let m := ⌈log ρ/ν⌉₊
  have ht : (m:ℝ)*ν ≤ log ρ+ν := by
    have := (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hρ) hh.le))
    have h₁ := mul_lt_mul_of_pos_right this hh
    rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at h₁
    exact h₁.le
  refine ⟨m,?_,?_,?_⟩
  · unfold m
    rw [Nat.ceil_le]
    push_cast
    rw [div_le_iff₀ hh]
    have := (div_le_iff₀' (by positivity : 0 < (2:ℝ)^(640*(k+3)))).mp hv
    exact le_trans (le_trans (Real.log_le_sub_one_of_pos hp) (by linarith only [hρ'])) this
  · rw [←log_le_iff_le_exp hp]
    exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have ha : ν ≤ 1/2 := hv'.trans (one_div_le_one_div_of_le (by norm_num)
    (by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ k))))
  have he : exp ν ≤ 1+2*ν := by
    refine (exp_bound_div_one_sub_of_interval hh.le (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-ν)]
    nlinarith
  refine (exp_le_exp.mpr ht).trans ?_
  rw [exp_add,exp_log hp]
  refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
  have := mul_le_mul hρ' hv' hh.le (by norm_num)
  rw [div_eq_mul_inv] at this ⊢
  linarith only [this]

theorem scale_word (hk : 8 ≤ k)
    (hn : (Nat.lcmUpto (3*(8*(k+3))+1):ℝ) ≤ 3^(3*(8*(k+3))+1))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 2) :
    ∃ r : ℝ, ScaleWord k r ∧ ρ ≤ r ∧ r ≤ ρ+4/2^k := by
  obtain ⟨u,v,_,hv,ha,hb,hh⟩ := scale_small hk
  have hl := scale_lower ha hb hv hn
  let ν := |(u:ℝ)*log 2-(v:ℝ)*log 3|
  obtain ⟨m,hm,he,hf⟩ := step_size hk hl hh hρ hρ'
  have h₁ : 4/(2:ℝ)^k ≤ 4 := div_le_self (by norm_num)
    (one_le_pow₀ (by norm_num))
  have h₂ : m*u+m*v ≤ scaleLength k := by
    have := Nat.mul_le_mul hm (by rw [Nat.pow_add];omega : u+v ≤ 2^(k+2))
    rw [←Nat.mul_add]
    exact this.trans (by unfold scaleLength;rw [←Nat.pow_add]
                         exact Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨exp (m*ν),⟨hρ.trans he,by unfold ν;linarith,?_⟩,he,hf⟩
  rcases le_total 0 ((u:ℝ)*log 2-(v:ℝ)*log 3) with h|h
  · refine ⟨2,3,m*u,m*v,Or.inl ⟨rfl,rfl⟩,h₂,?_⟩
    rw [log_exp,show ν = _ from abs_of_nonneg h]
    push_cast
    ring
  refine ⟨3,2,m*v,m*u,Or.inr ⟨rfl,rfl⟩,by omega,?_⟩
  rw [log_exp,show ν = _ from abs_of_nonpos h]
  push_cast
  ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_size
#print axioms A211384Rounding.LastFall.scale_word
