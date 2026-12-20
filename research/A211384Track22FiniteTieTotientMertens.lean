import A211384Track22FiniteTieTotientEuler

/-!
# Mertens control with the binary length as splitting point
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

theorem tie_euler_log (hx : 0<x) : Real.log x ≤ (x.log2 : ℝ)+1 := by
  have h : (x:ℝ) ≤ 2^(x.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=x)).le
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h'
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact h'.trans (by nlinarith [show (0:ℝ) ≤ x.log2 by positivity])

theorem tie_euler_cost (hx : 0<x) (hu : 0<u) :
    (∑ p∈x.primeFactors, Real.log p/(p+1:ℝ)) ≤
      Real.log u + 10 + Real.log x/u := by
  have hu' : (0:ℝ)<u := by positivity
  let S := x.primeFactors
  have hs : ∀ p∈S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hh : (∑ p∈S, Real.log p) ≤ Real.log x := by
    rw [←Real.log_prod (f:=fun p:ℕ=>(p:ℝ))
      (fun p hp => by exact_mod_cast (hs p hp).ne_zero),←Nat.cast_prod]
    have hp' := prod_pos (s:=S) (f:=fun p=>p) (fun p hp=>(hs p hp).pos)
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))
  have hl : (∑ p∈S with p ≤ u, OffsetSieve.cost p) ≤ Real.log u + 10 := by
    apply le_trans _ (OffsetSieve.mert_bounds hu).2
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,hs _ (mem_filter.mp hp).1⟩
    exact fun p hp _ => OffsetSieve.cost_nonneg (Nat.mem_primesLE.mp hp).2
  apply le_trans _ (add_le_add hl (div_le_div_of_nonneg_right hh hu'.le))
  rw [sum_filter,Finset.sum_div,←Finset.sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h₁ : (1:ℝ)<p := by exact_mod_cast (hs _ hp).one_lt
  have h₂ := Real.log_nonneg h₁.le
  split
  · unfold OffsetSieve.cost
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_left h₂ (by linarith)
      (by linarith)) (div_nonneg h₂ hu'.le)
  · rename_i h₃
    rw [zero_add]
    exact div_le_div_of_nonneg_left h₂ hu' (by exact_mod_cast (by omega : u ≤ p+1))

end A211384Rounding
#print axioms A211384Rounding.tie_euler_log
#print axioms A211384Rounding.tie_euler_cost
