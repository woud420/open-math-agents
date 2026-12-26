import A211384Track22RecoverScaleSample

/-!
# For each prime denominator construct a nearby reachable ratio
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter
variable {J B A : ℕ}

theorem scale_slope (hj : 100 ≤ J) (hb : J ≤ b) (hp : b.Prime) :
    ∃ A : ℕ, b.Coprime A ∧ 1+60/J ≤ 12*A/(b:ℝ) ∧ 12*A/(b:ℝ) ≤ 1+72/J := by
  let x : ℝ := (1+60/J)*b/12
  let A := ⌈x⌉₊
  have h₀ : (100:ℝ) ≤ J := by exact_mod_cast hj
  have h₁ : (J:ℝ) ≤ b := by exact_mod_cast hb
  have h₂ : (0:ℝ) < J := by linarith
  have h₃ : (0:ℝ) < b := by linarith
  have hl : 1+60/J ≤ 12*A/(b:ℝ) := by
    rw [le_div_iff₀ h₃,mul_comm (12:ℝ)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 12)).mp (Nat.le_ceil x)
  have hu : 12*A/(b:ℝ) ≤ 1+72/J := by
    have hx : (A:ℝ) < x+1 := Nat.ceil_lt_add_one (by unfold x;positivity)
    have hs : 12/(b:ℝ) ≤ 12/J := div_le_div_of_nonneg_left (by norm_num) h₂ h₁
    rw [div_le_iff₀ h₃]
    rw [div_le_iff₀ h₃] at hs
    unfold x at hx
    simp only [div_eq_mul_inv] at hs hx ⊢
    linarith
  have hv : (0:ℝ) < 12*A/(b:ℝ) := lt_of_lt_of_le (by positivity) hl
  have ht : (1:ℝ)+72/J ≤ 2 := by
    have : 72/(J:ℝ) ≤ 1 := by rw [div_le_iff₀ h₂];linarith
    linarith
  have hh := (div_le_iff₀ h₃).mp (hu.trans ht)
  have hd := (lt_div_iff₀ h₃).mp hv
  have ha : 0 < A := by exact_mod_cast (show 0 < (A:ℝ) by linarith)
  have hb' : A < b := by exact_mod_cast (show (A:ℝ) < b by linarith)
  exact ⟨A,hp.coprime_iff_not_dvd.mpr (fun h => hb'.not_ge (Nat.le_of_dvd ha h)),hl,hu⟩

def scaleReady (k : ℕ) :=
  8 ≤ k ∧ (Nat.lcmUpto (3*(8*(k+3))+1):ℝ) ≤ 3^(3*(8*(k+3))+1)

theorem scale_ready : ∀ᶠ k : ℕ in Filter.atTop, scaleReady k := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp scale_den
  filter_upwards [Filter.eventually_ge_atTop (n+8)] with k hk
  exact ⟨by omega,hn _ (by omega)⟩

theorem scale_choose (hj : 100 ≤ J) (hb : J ≤ b) (hp : b.Prime)
    (hk : scaleReady k) (ht : 0 < B) (hf : 4*B*J ≤ 2^k) :
    ∃ μ : ℝ, ScaleSample k J B b μ := by
  obtain ⟨A,ha,hl,hu⟩ := scale_slope hj hb hp
  have h₀ : (100:ℝ) ≤ J := by exact_mod_cast hj
  have h₂ : (0:ℝ) < J := by linarith
  have hx : 72/(J:ℝ) ≤ 1 := by rw [div_le_iff₀ h₂];linarith
  obtain ⟨μ,hm,he,hw⟩ := scale_word hk.1 hk.2
    (le_trans (show (1:ℝ) ≤ 1+60/J from le_add_of_nonneg_right (by positivity)) hl)
    (hu.trans (by linarith))
  have h₃ : 4/(2:ℝ)^k ≤ 1/B/J := by
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←mul_assoc]
    exact_mod_cast hf
  have h₄ : 1/(B:ℝ)/J ≤ 1/J :=
    div_le_div_of_nonneg_right (div_le_self (by norm_num) (by exact_mod_cast ht)) h₂.le
  have hv : μ ≤ 12*A/(b:ℝ)+1/B/J := hw.trans (by gcongr)
  refine ⟨μ,hm,hl.trans he,?_,fun p => ?_⟩
  · have hh := hv.trans (add_le_add hu h₄)
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,(by positivity : 0 ≤ (J:ℝ)⁻¹)]
  obtain ⟨u,hh⟩ := strip_cover hj hb (hl.trans he) he hv p
  exact ⟨A,u,ha,hh⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_slope
#print axioms A211384Rounding.LastFall.scale_ready
#print axioms A211384Rounding.LastFall.scale_choose
