import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

def ap (M n : ℕ) : ℝ := if n ≡ 1 [MOD M] then 1 else 0
def bit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

theorem ap_count {M d : ℕ} (hM : 0<M) (hd : 0<d) (hc : M.Coprime d) (N : ℕ) :
    |(∑ n ∈ range N, ap M n * bit d n) - (N : ℝ) / M / d| ≤ 1 := by
  let v := (Nat.chineseRemainder hc 1 0).val
  have hv : ∀ n, ap M n * bit d n = if n ≡ v [MOD M*d] then (1 : ℝ) else 0 := by
    intro n
    have hh : n ≡ v [MOD M*d] ↔ n ≡ 1 [MOD M] ∧ d∣n := by
      rw [←Nat.modEq_and_modEq_iff_modEq_mul hc,←Nat.modEq_zero_iff_dvd]
      exact and_congr
        ⟨fun h => h.trans (Nat.chineseRemainder hc 1 0).property.1,
         fun h => h.trans (Nat.chineseRemainder hc 1 0).property.1.symm⟩
        ⟨fun h => h.trans (Nat.chineseRemainder hc 1 0).property.2,
         fun h => h.trans (Nat.chineseRemainder hc 1 0).property.2.symm⟩
    simp only [hh,ap,bit]
    split_ifs <;> simp_all only [mul_zero,mul_one,and_self,not_false_eq_true]
  have hr := Nat.mul_pos hM hd
  simp_rw [hv]
  rw [Finset.sum_boole, ←Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hr,
    div_div, ←Nat.cast_mul]
  have hl : ((N/(M*d) : ℕ) : ℝ) ≤ N / ((M*d : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self _ _
  have hu : (N : ℝ) / ((M*d : ℕ) : ℝ) < ((N/(M*d) : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ N hr
  rw [abs_le,Nat.cast_add]
  split <;> simp only [Nat.cast_one,Nat.cast_zero] <;> constructor <;> linarith


end
end OffsetSieve
