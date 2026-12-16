import A211384TenthMain
import A211384TenthBound

/-!
# The tail of the Chebyshev combination and its interval contribution
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem pointwise {i z : ℕ} (hi : 0 < i) :
    (dots (z/i) plus : ℝ)*Λ i - (dots (z/i) minus : ℝ)*Λ i ≤
    10000*((if i ≤ z/9 then Λ i else (0:ℝ))-(if i ≤ z/10 then Λ i else (0:ℝ)))+
    535384*(if i ≤ z/31500 then Λ i else (0:ℝ)) := by
  have hp := vonMangoldt_nonneg (n:=i)
  have h (j : ℕ) (hj : 0 < j) : i≤z/j ↔ j≤z/i := by
    rw [Nat.le_div_iff_mul_le hj,Nat.le_div_iff_mul_le hi,mul_comm]
  simp only [←sub_mul,h 9 (by decide),h 10 (by decide),h 31500 (by decide)]
  by_cases ht : 31500 ≤ z/i
  · have ha := (dots_le (z/i) plus).trans_eq totals.1
    rw [if_pos (by omega),if_pos (by omega),if_pos ht]
    have h₁ : (dots (z/i) plus:ℝ) ≤ 535384 := by exact_mod_cast ha
    have h₂ := Nat.cast_nonneg (α:=ℝ) (dots (z/i) minus)
    linarith only [mul_le_mul_of_nonneg_right (show (dots (z/i) plus:ℝ) -
      (dots (z/i) minus:ℝ) ≤ 535384 by linarith) hp]
  rw [if_neg ht]
  have hl := kernel_bound (lt_of_not_ge ht)
  by_cases h₁ : 9 ≤ z/i
  · rw [if_pos h₁]
    by_cases h₂ : 10 ≤ z/i
    · rw [if_pos h₂]
      rw [if_neg (by omega),add_zero] at hl
      have hf := Nat.cast_le (α:=ℝ) |>.mpr hl
      linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) hp]
    rw [if_neg h₂]
    rw [if_pos (by omega)] at hl
    have hh : (dots (z/i) plus : ℝ) ≤ (dots (z/i) minus : ℝ)+10000 := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hh) hp]
  rw [if_neg h₁,if_neg (by omega)]
  rw [if_neg (by omega),add_zero] at hl
  have hf := Nat.cast_le (α:=ℝ) |>.mpr hl
  linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) hp]

theorem bill_cost {z k : ℕ} (hz : z=30*base*k) :
    bill base k plus - bill base k minus ≤
      10000*(ψ (z/9:ℕ)-ψ (z/10:ℕ))+535384*ψ (z/31500:ℕ) := by
  have h (j : ℕ) :
      ψ (z/j:ℕ) = ∑ i ∈ Ioc 0 z, if i ≤ z/j then Λ i else (0:ℝ) := by
    rw [psi,Nat.floor_natCast,←sum_filter]
    congr 1
    ext i
    simp only [mem_Ioc,mem_filter]
    have := Nat.div_le_self z j
    omega
  rw [bill_formula hz good.1,bill_formula hz good.2,h 9,h 10,h 31500,
    ←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i hi => pointwise (mem_Ioc.mp hi).1

end A211384Tenth
#print axioms A211384Tenth.bill_cost
