import A211384Six18Bounds
import A211384Six18Sweep

/-!
# Interpolation at multiples of fifteen and eighteen
-/
noncomputable section
namespace A211384Six18
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 hiding tailCost allows passes
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {n m i j : ℕ} {L : List Row}

theorem agree (h : grid L) (h₁ : n/15=m/15) (h₂ : n/18=m/18) :
    pack n L = pack m L := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    simp only [grid,Bool.and_eq_true,decide_eq_true_eq] at h
    have heq : n/r.d=m/r.d := by
      rcases h.1 with ⟨k,hk⟩|⟨k,hk⟩ <;>
        rw [hk,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] <;> first | rw [h₁] | rw [h₂]
    simp only [pack,Row.item,heq,ih h.2]

theorem inspect (h : window 0 15000) (hn : n<1350000) :
    ∃ m, test m ∧ n/15=m/15 ∧ n/18=m/18 := by
  let k := n/90
  have hh := h ⟨k,by unfold k;omega⟩
  change step (0+k)=true at hh
  simp only [zero_add,step,Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := hh
  by_cases h0 : n<90*k+15
  · exact ⟨_,h₀,by unfold k at *;omega,by unfold k at *;omega⟩
  by_cases h1 : n<90*k+18
  · exact ⟨_,h₁,by unfold k at *;omega,by unfold k at *;omega⟩
  by_cases h2 : n<90*k+30
  · exact ⟨_,h₂,by unfold k at *;omega,by unfold k at *;omega⟩
  by_cases h3 : n<90*k+36
  · exact ⟨_,h₃,by unfold k at *;omega,by unfold k at *;omega⟩
  by_cases h4 : n<90*k+45
  · exact ⟨_,h₄,by unfold k at *;omega,by unfold k at *;omega⟩
  by_cases h5 : n<90*k+54
  · exact ⟨_,h₅,by unfold k at *;omega,by unfold k at *;omega⟩
  by_cases h6 : n<90*k+60
  · exact ⟨_,h₆,by unfold k at *;omega,by unfold k at *;omega⟩
  by_cases h7 : n<90*k+72
  · exact ⟨_,h₇,by unfold k at *;omega,by unfold k at *;omega⟩
  by_cases h8 : n<90*k+75
  · exact ⟨_,h₈,by unfold k at *;omega,by unfold k at *;omega⟩
  exact ⟨_,h₉,by unfold k at *;omega,by unfold k at *;omega⟩

theorem checked_entry (h : window 0 15000) (n j : ℕ) (hj : j<9) (hn : n<1350000) :
    pick (pack n data) j ≤ shift + tailCost n + allows n j := by
  obtain ⟨m,ht,h₁,h₂⟩ := inspect h hn
  have h₃ : tailCost n=tailCost m := by
    have h₀ (x : ℕ) : (15*x≤n) ↔ (15*x≤ m) := by omega
    have he (x c : ℕ) : (if 15*x≤n then c else 0) = (if 15*x≤ m then c else 0) := if_congr (h₀ x) rfl rfl
    unfold tailCost
    rw [show 33150=15*2210 by decide,show 184350=15*12290 by decide,
      show 223950=15*14930 by decide,show 285150=15*19010 by decide,
      show 522750=15*34850 by decide,show 1350000=15*90000 by decide,he,he,he,he,he,he]
  have h₄ : allows n j=allows m j := by
    unfold allows
    split_ifs <;> omega
  rw [agree fine h₁ h₂,h₃,h₄]
  simp only [test,passes,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact ht j hj

theorem ceiling (h : window 0 15000) (n i : ℕ) :
    value data n i ≤ (tailCost n:ℝ) + allows n (col i) := by
  by_cases hn : n<1350000
  · have h₀ : (pick (pack n data) (col i):ℝ) ≤ (shift:ℝ)+tailCost n+allows n (col i) := by
      exact_mod_cast checked_entry h n _ (col_le _) hn
    rw [from_pack clean_data bounds.2.1,bounds.1] at h₀
    linarith
  have h₀ := value_bound clean_data n i
  have h₁ : totalCap data ≤ tailCost n := by
    apply bounds.2.2.1.trans
    unfold tailCost
    split_ifs <;> omega
  exact h₀.trans ((Nat.cast_le.mpr h₁).trans (le_add_of_nonneg_right (by positivity)))

end A211384Six18
#print axioms A211384Six18.inspect
#print axioms A211384Six18.ceiling
