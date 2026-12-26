import A211384Track22RecoverLogSign

/-!
# Absolute value of the auxiliary polynomial on a full and a shortened interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset

variable {U : ℕ → ℤ} {u : ℝ}

theorem logValue_upper (hu : u ∈ Set.Ioo ((b+j:ℕ):ℝ) ((b+j+1:ℕ):ℝ))
    (hj : j < 32) (hi : i < 32) : |logValue b i u| ≤ 2^12 := by
  have h₁ : (i:ℝ) ≤ 32 := by exact_mod_cast hi.le
  have h₂ : (j:ℝ) ≤ 32 := by exact_mod_cast hj.le
  have h₃ : (0:ℝ) ≤ i := by positivity
  have h₄ : (0:ℝ) ≤ j := by positivity
  rw [logValue,abs_mul,show (2:ℝ)^12=64*64 by norm_num]
  rcases hu with ⟨h,h'⟩
  push_cast at *
  apply mul_le_mul _ _ (abs_nonneg _) (by norm_num) <;>
    rw [abs_sub_le_iff] <;> constructor <;> linarith

theorem logRoot_lower (hu : u ∈ Set.Ioo (((b+j:ℕ):ℝ)+1/4) (((b+j:ℕ):ℝ)+3/4))
    (i : ℕ) : 1/4 ≤ |u-(i:ℝ)| := by
  rcases le_or_gt i (b+j) with hi|hi
  · have ht : (i:ℝ) ≤ ((b+j:ℕ):ℝ) := by exact_mod_cast hi
    exact le_trans (by linarith [hu.1]) (le_abs_self _)
  have ht : ((b+j+1:ℕ):ℝ) ≤ (i:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
  rw [Nat.cast_succ] at ht
  exact le_trans (by linarith [hu.2]) (neg_le_abs _)

theorem logBlock_upper (hn : 0 < n) (hj : j < 32)
    (hu : u ∈ Set.Ioo ((b+j:ℕ):ℝ) ((b+j+1:ℕ):ℝ)) (U : ℕ → ℤ) :
    |(logBlock b (logExp n U) 32).eval₂ (Int.castRingHom ℝ) u| ≤ 2^(768*n) := by
  rw [logBlock_eval,abs_prod]
  calc
    _ ≤ ∏ _i ∈ range 32, ((2:ℝ)^12)^(2*n) := by
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun i hi => ?_
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (logValue_upper hu hj (mem_range.mp hi)) _).trans
        (pow_le_pow_right₀ (by norm_num) (logExp_bounds hn U i).2)
    _ = _ := by rw [prod_const,card_range,←pow_mul,←pow_mul];ring_nf

theorem logBlock_lower (hn : 0 < n)
    (hu : u ∈ Set.Ioo (((b+j:ℕ):ℝ)+1/4) (((b+j:ℕ):ℝ)+3/4)) (U : ℕ → ℤ) :
    1/2^(256*n) ≤ |(logBlock b (logExp n U) 32).eval₂ (Int.castRingHom ℝ) u| := by
  rw [logBlock_eval,abs_prod]
  calc
    _ = ∏ _i ∈ range 32, ((1:ℝ)/2^4)^(2*n) := by
      rw [prod_const,card_range,←pow_mul,div_pow,one_pow,←pow_mul]
      congr 2
      ring
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
      rw [abs_pow]
      have hh : (1:ℝ)/2^4 ≤ |logValue b i u| := by
        rw [logValue,abs_mul,show (1:ℝ)/2^4=1/4*(1/4) by norm_num]
        exact mul_le_mul (logRoot_lower hu _) (logRoot_lower hu _) (by norm_num) (abs_nonneg _)
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (logExp_bounds hn U i).2).trans (pow_le_pow_left₀ (by norm_num) hh _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logValue_upper
#print axioms A211384Rounding.LastFall.logRoot_lower
#print axioms A211384Rounding.LastFall.logBlock_upper
#print axioms A211384Rounding.LastFall.logBlock_lower
