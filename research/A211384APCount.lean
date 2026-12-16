import A211384APBudget

/-!
# Discarding prime powers and the rounding loss
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

variable {m z l u : ℕ} {C : Twist}

open scoped Classical

def Twist.selected (C : Twist) (m u : ℕ) := (Ioc m u).filter (fun i ↦ i.Prime ∧ C.value i ≠ 1)

theorem target_count (hχ : ∀ i, |C.value i|≤1) (hu : u≤z) (hm : m≤z) :
    C.target l u ≤ ψ (z:ℝ) - θ (z:ℝ) + (m-l:ℕ)*log z + (C.selected m u).card*log z := by
  let S := C.selected m u
  have hs : S ⊆ Ioc 0 z := (filter_subset ..).trans (Ioc_subset_Ioc (Nat.zero_le _) hu)
  have ht : Ioc l m ⊆ Ioc 0 z := Ioc_subset_Ioc (Nat.zero_le _) hm
  have hlog := log_natCast_nonneg z
  calc
    C.target l u ≤ ∑ i ∈ Ioc l u, ((if ¬i.Prime then Λ i else 0) +
        (if i ∈ Ioc l m then log z else 0) + (if i ∈ S then log z else 0)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi₀,hi₁⟩ := mem_Ioc.mp hi
      have h₀ := (abs_le.mp (hχ i)).1
      have h₁ := mul_le_of_le_one_left (vonMangoldt_nonneg (n:=i))
        (show (1-C.value i)/2≤1 by linarith)
      have h₂ : Λ i ≤ log z := vonMangoldt_le_log.trans
        (log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hi₁.trans hu))
      by_cases hp : i.Prime
      · rw [if_neg (not_not.mpr hp)]
        by_cases he : C.value i = 1
        · rw [he]
          split_ifs <;> linarith
        by_cases h : i ≤ m
        · rw [if_pos (mem_Ioc.mpr ⟨hi₀,h⟩)]
          split <;> linarith
        have hs' : i ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi₁⟩,hp,he⟩
        rw [if_pos hs']
        split <;> linarith
      · rw [if_pos hp]
        split_ifs <;> linarith
    _ ≤ ∑ i ∈ Ioc 0 z, ((if ¬i.Prime then Λ i else 0) +
        (if i ∈ Ioc l m then log z else 0) + (if i ∈ S then log z else 0)) := by
      apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) hu)
      intro i _ _
      have := vonMangoldt_nonneg (n:=i)
      split_ifs <;> positivity
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,←sum_filter,
        psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,filter_mem_eq_inter,
        inter_eq_right.mpr ht,filter_mem_eq_inter,inter_eq_right.mpr hs,
        sum_const,sum_const,Nat.card_Ioc,nsmul_eq_mul,nsmul_eq_mul]

theorem card_selected (hχ : ∀ i, |C.value i|≤1) (hz₀ : 10^38≤z) (hu : u≤z) (hm : m≤z)
    (hr : m-l ≤ 10^29) (hw : (z:ℝ) ≤ 5000*C.target l u) :
    100001 < (C.selected m u).card := by
  by_contra! hc
  have h₀ : (10:ℝ)^38≤z := by exact_mod_cast hz₀
  have h₁ : 0<(z:ℝ) := by linarith
  have h₂ := log_le_sub_one_of_pos (show 0<(z:ℝ)/2^126 by positivity)
  rw [log_div h₁.ne' (by positivity),log_pow] at h₂
  norm_num at h₂
  have hlog : log z ≤ (z:ℝ)/10^35 := by linarith [log_two_lt_d9]
  have h₃ := psi_sub_theta_le (show 1 ≤ (z:ℝ) by linarith)
  have h₄ := (A211384SixthBand.light (x:=z) (y:=z) (by linarith) le_rfl).2
  have h₅ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr : ((m-l:ℕ):ℝ)≤10^29) (log_natCast_nonneg z)
  have h₆ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc : ((C.selected m u).card:ℝ) ≤ 100001) (log_natCast_nonneg z)
  linarith only [hw,h₀,hlog,h₃,h₄,h₅,h₆,target_count (l:=l) hχ hu hm]

end A211384AP
#print axioms A211384AP.target_count
#print axioms A211384AP.card_selected
