import A211384ShortWeigh

/-!
# Logarithmic sums twisted by a character with bounded partial sums
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

structure Twist where
  value : ℕ → ℝ
  part : ℕ → ℕ
  zero : part 0 = 0
  small : ∀ i, part i ≤ 1
  step : ∀ i, (part (i+1):ℝ) = part i + value (i+1)
  mul : ∀ i j, value (i*j) = value i * value j

namespace Twist
variable (C : Twist)

def total : ℕ → ℝ
  | 0 => 0
  | m+1 => total m + C.value (m+1)*log (m+1:ℕ)

theorem limits (m : ℕ) :
    (C.part m:ℝ)*log m-log m ≤ C.total m ∧ C.total m ≤ (C.part m:ℝ)*log m := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have hl : log m ≤ log (m+1:ℕ) := by
      by_cases h : m=0
      · simp [h]
      exact log_le_log (by positivity) (by push_cast;linarith)
    have h₀ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (C.part m))
    have h₁ : (C.part m:ℝ) ≤ 1 := by exact_mod_cast C.small m
    have h₂ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h₁)
    rw [total,C.step]
    constructor <;> linarith

theorem bound (m : ℕ) : |C.total m| ≤ log m := by
  obtain ⟨hl,hu⟩ := C.limits m
  have h₀ := log_natCast_nonneg m
  have h₁ : (C.part m:ℝ) ≤ 1 := by exact_mod_cast C.small m
  have := mul_le_mul_of_nonneg_right h₁ h₀
  have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (C.part m)) h₀
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem formula (m b : ℕ) (hb : m ≤ b) :
    C.total m = ∑ i ∈ Ioc 0 b, (C.part (m/i):ℝ)*C.value i*Λ i := by
  induction m with
  | zero => simp [total,C.zero]
  | succ m ih =>
    have hu : (m+1).divisors ⊆ Ioc 0 b := by
      intro i hi
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hi
      exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hb⟩
    have hf : (Ioc 0 b).filter (· ∈ (m+1).divisors) = (m+1).divisors :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr hu)
    rw [total, ih (by omega), ←vonMangoldt_sum, ←hf, sum_filter, mul_sum, ←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [Nat.mem_divisors, and_iff_left (by omega : m+1≠0)]
    by_cases h : i ∣ m+1
    · have he : C.value (m+1) = C.value (m/i+1)*C.value i := by
        rw [←C.mul,←Nat.succ_div_of_dvd h,Nat.div_mul_cancel h]
      rw [if_pos h,Nat.succ_div_of_dvd h,C.step,he]
      ring
    rw [if_neg h,Nat.succ_div_of_not_dvd h,mul_zero,add_zero]

end Twist

end A211384AP
#print axioms A211384AP.Twist.formula
#print axioms A211384AP.Twist.bound
