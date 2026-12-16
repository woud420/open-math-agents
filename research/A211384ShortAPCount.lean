import A211384ShortAPUpper
import A211384ShortAPMargin

/-!
# Counting primes outside the class one modulo 16380
-/
noncomputable section
namespace A211384Short
open Finset Real
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

open Chebyshev

theorem avoids_count {m : ℕ} (hm : 2^127 ≤ m) :
    100001 < #((Ioc m (10*m/9)).filter (fun p => p.Prime ∧ p%16380≠1)) := by
  let n := 10*m/9
  let S := (Ioc m n).filter (fun p => p.Prime ∧ p%16380≠1)
  have he : θ (m:ℝ)+(∑ i ∈ Ioc m n with i.Prime, log i)=θ (n:ℝ) := by
    rw [theta,theta,Nat.floor_natCast,Nat.floor_natCast,sum_filter,sum_filter,sum_filter]
    rw [←sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (show m ≤ n by unfold n;omega)]
  rw [←sum_filter_add_sum_filter_not _ (fun p => p%16380=1),filter_filter,filter_filter] at he
  have hu := ap_upper hm
  have hl := ap_margin hm
  have hs : (∑ i ∈ S, log i) ≤ (#S:ℝ)*log n := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    have hh := mem_Ioc.mp (mem_filter.mp hi).1
    exact log_le_log (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast hh.2)
  change 100001 < #S
  by_contra! h
  have hx : (#S:ℝ) ≤ 100001 := by exact_mod_cast h
  have hy := mul_le_mul_of_nonneg_right hx (log_natCast_nonneg n)
  unfold S at hs hy
  unfold n at he hs hy
  linarith only [he,hu,hl,hs,hy]

end A211384Short
#print axioms A211384Short.avoids_count
