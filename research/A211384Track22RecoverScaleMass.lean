import A211384Track22RecoverScaleMean

/-!
# A quantitative nonzero value after clearing the endpoints
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Filter
variable {U V : ℕ}

theorem scale_gap (hn : Even n) :
    1/2^(14*n+5) ≤ scaleI n 2-scaleI n 3 := by
  have h₁ := (scale_mono hn (by norm_num : (2:ℝ) ≤ 2)
    (by norm_num : (9/4:ℝ) ≤ 4) (by norm_num)).1 (by norm_num)
  have h₂ := (scale_mono hn (by norm_num : (2:ℝ) ≤ 11/4)
    (by norm_num : (3:ℝ) ≤ 4) (by norm_num)).1 (by norm_num)
  obtain ⟨u,hu,he⟩ := scale_mean hn (by norm_num : (2:ℝ) ≤ 9/4)
    (by norm_num : (9/4:ℝ) < 11/4)
  have hh := scale_interior hu.1.le (by linarith [hu.2])
    (le_trans (by linarith [hu.2] : 1/4 ≤ -(u-3)) (neg_le_abs _))
  have hp : 0 < u := by linarith [hu.1]
  have ht : 1/16 ≤ -(u-3)/u := by
    rw [le_div_iff₀ hp];linarith [hu.2]
  have hw := mul_le_mul ht (pow_le_pow_left₀ (by positivity) hh n) (by positivity)
    (by linarith)
  rw [div_pow,one_pow,←pow_mul,neg_div,neg_mul] at hw
  rw [pow_add,mul_comm _ ((2:ℝ)^5),←div_div]
  have hf : 1/(2:ℝ)^5 / 2^(14*n) = 1/2*(1/16*(1/2^(14*n))) := by ring
  rw [hf]
  linarith only [he,hw,h₁,h₂]

noncomputable def scaleMass (n U V : ℕ) :=
  (Nat.lcmUpto (3*n+1):ℝ)*
    (U*(scaleI n 2-scaleI n 3) + V*(scaleI n 4-scaleI n 3))

theorem scale_mass_low (hn : Even n) (hu : 0 < U) (V : ℕ) :
    1/2^(14*n+5) ≤ scaleMass n U V := by
  have hh := scale_gap hn
  have hs := (scale_mono hn (by norm_num : (2:ℝ) ≤ 3)
    (le_refl (4:ℝ)) (by norm_num)).2 le_rfl
  have he := le_mul_of_one_le_left (show 0 ≤ scaleI n 2-scaleI n 3 by
    exact (by positivity : (0:ℝ) ≤ 1/2^(14*n+5)).trans hh)
    (by exact_mod_cast hu : (1:ℝ) ≤ U)
  have ht := add_nonneg (mul_nonneg (Nat.cast_nonneg U)
    ((by positivity : (0:ℝ) ≤ 1/2^(14*n+5)).trans hh))
    (mul_nonneg (Nat.cast_nonneg V) (sub_nonneg.mpr hs))
  exact (hh.trans (he.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg V) (sub_nonneg.mpr hs))))).trans
    (le_mul_of_one_le_left ht (by exact_mod_cast Nat.lcmUpto_pos _))

theorem scale_mass_high (hn : Even n) (hu : U+V ≤ 2^k)
    (hd : (Nat.lcmUpto (3*n+1):ℝ) ≤ 3^(3*n+1)) (hk : 8*(k+3) ≤ n) :
    scaleMass n U V ≤ 1/2 := by
  have hx := scale_abs hn (by norm_num : (2:ℝ) ≤ 2)
    (by norm_num : (3:ℝ) ≤ 4) (by norm_num)
  have hy := scale_abs hn (by norm_num : (2:ℝ) ≤ 3)
    (le_refl (4:ℝ)) (by norm_num)
  rw [abs_sub_comm] at hx
  have hh := add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (Nat.cast_nonneg U))
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hy) (Nat.cast_nonneg V))
  rw [←add_mul] at hh
  have he : (U:ℝ)+V ≤ 2^k := by exact_mod_cast hu
  have hw := hh.trans (mul_le_mul_of_nonneg_right he (by positivity))
  refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_)
  have hp : 6*(2:ℝ)^k ≤ (30/27:ℝ)^n := by
    have h₁ : (6:ℝ)*2^k ≤ 2^(3+k) := by rw [pow_add];gcongr;norm_num
    exact h₁.trans ((pow_le_pow_left₀ (by norm_num)
      (show (2:ℝ) ≤ (30/27)^8 by norm_num) _).trans
      (by rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) (by omega)))
  rw [div_pow,le_div_iff₀ (by positivity)] at hp
  rw [pow_succ,pow_mul,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀
    (by positivity) (by norm_num)]
  norm_num
  linarith only [hp]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_gap
#print axioms A211384Rounding.LastFall.scale_mass_low
#print axioms A211384Rounding.LastFall.scale_mass_high
