import A211384Track22RecoverScaleForm
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Small positive logarithmic steps with a polynomial height bound
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Real

theorem scale_small (hm : 8 ≤ k) :
    ∃ a b : ℕ, 0 < b ∧ b ≤ 2^k ∧ b < a ∧ a < 2*b ∧
      |(a:ℝ)*log 2-(b:ℝ)*log 3| ≤ 1/2^k := by
  obtain ⟨j,b,hb,hh,hl⟩ := exists_int_int_abs_mul_sub_le (log 3/log 2) (Nat.two_pow_pos k)
  push_cast at hl
  have h₁ : 0 < log 2 := log_pos (by norm_num)
  have h₂ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have ht := mul_le_mul_of_nonneg_right hl h₁.le
  rw [←abs_of_pos h₁] at ht
  rw [←abs_mul,abs_of_pos h₁,sub_mul,mul_assoc,div_mul_cancel₀ _ h₁.ne'] at ht
  have hg : 1/((2:ℝ)^k+1)*log 2 ≤ 1/2^k := (mul_le_of_le_one_right (by positivity) h₂).trans
    (one_div_le_one_div_of_le (by positivity) (by linarith))
  have he := ht.trans hg
  have hk : 1/(2:ℝ)^k ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (by exact le_trans (by norm_num : (8:ℝ) ≤ 2^8) (pow_le_pow_right₀ (by norm_num) hm))
  have h₃ : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have h₄ : (b:ℝ) < j := by
    apply lt_of_mul_lt_mul_right _ h₁.le
    have := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ log 3-log 2 by
      linarith [log_three_gt_d9,log_two_lt_d9])
    linarith [(le_abs_self _).trans (he.trans hk),log_three_gt_d9,log_two_lt_d9]
  have h₅ : (j:ℝ) < 2*b := by
    apply lt_of_mul_lt_mul_right _ h₁.le
    have := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 2*log 2-log 3 by
      linarith [log_two_gt_d9,log_three_lt_d9])
    linarith [(neg_le_abs _).trans (he.trans hk),log_two_gt_d9,log_three_lt_d9]
  have hj : b < j := by exact_mod_cast h₄
  have hj' : j < 2*b := by exact_mod_cast h₅
  refine ⟨j.toNat,b.toNat,by omega,by omega,by omega,by omega,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ j),
    ← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ b),abs_sub_comm]
  exact he

theorem scale_lower (ha : v < u) (hb : u < 2*v) (hv : v ≤ 2^k)
    (hn : (Nat.lcmUpto (3*(8*(k+3))+1):ℝ) ≤ 3^(3*(8*(k+3))+1)) :
    1/2^(640*(k+3)) ≤ |(u:ℝ)*log 2-(v:ℝ)*log 3| := by
  let U := 2*v-u
  let V := u-v
  have hu : U+2*V = u := by unfold U V;omega
  have he : U+V = v := by unfold U V;omega
  have ht := scale_form (show Even (8*(k+3)) from ⟨4*(k+3),by ring⟩)
    (show 0 < U by unfold U;omega) (he.le.trans hv) hn le_rfl
  rw [show 640*(k+3) = 80*(8*(k+3)) by ring,←hu,←he]
  push_cast
  exact ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_small
#print axioms A211384Rounding.LastFall.scale_lower
