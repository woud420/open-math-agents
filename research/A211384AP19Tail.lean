import A211384AP19Grid
import A211384AP19Cost
import A211384Band18Tail

/-!
# Logarithmic mass on the shorter interval
-/
noncomputable section
namespace A211384AP19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 (takeSum takeSum_add takeSum_term)
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {z k : ℕ}

theorem psi_fine (hz : 10^39 ≤ z) (d : ℕ) (hd : 0<d) (hd' : d ≤ 1000000) :
    ψ (z/d:ℕ) ≤ 1079/1000/d*(z:ℝ) := by
  have ht : 10^33 ≤ z/d := by
    rw [Nat.le_div_iff_mul_le hd]
    omega
  apply (A211384SixthBand.upper (x:=(z/d:ℕ)) (by exact_mod_cast ht)).trans
  have hh : (((z/d:ℕ):ℝ)) ≤ (z:ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self z d
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤1079/1000)).trans_eq (by ring)

theorem tail_upper (hz : 10^39 ≤ z) : takeSum z tailCost ≤ 95000*(z:ℝ) := by
  unfold tailCost
  rw [takeSum_add,takeSum_add,takeSum_add,takeSum_add,takeSum_add,
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide),
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide),
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide)]
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) z,psi_fine hz 14500 (by decide) (by decide),
    psi_fine hz 93500 (by decide) (by decide),
    psi_fine hz 102000 (by decide) (by decide),
    psi_fine hz 196500 (by decide) (by decide),
    psi_fine hz 357000 (by decide) (by decide),
    psi_fine hz 390000 (by decide) (by decide)]

def prize (z : ℕ) := ∑ i ∈ Ioc 0 z, (allows (z/i) (col i):ℝ)*Λ i

theorem mass (h : window 0 13000) (hz : z=30*common*k) (hx : 10^39≤z) :
    13000*(z:ℝ) ≤ prize z := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := bounds
  have h₅ := cost_lower clean_data (by decide : 0<common) ((by decide : 10^37≤10^39).trans hx)
    hz h₁ h₂ h₃ h₄
  have hu : cost common k z data ≤ takeSum z tailCost + prize z := by
    rw [cost_formula clean_data hz h₁ h₂,takeSum,prize,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (ceiling h _ _) vonMangoldt_nonneg
  push_cast at h₅
  linarith only [h₅,hu,tail_upper hx,Nat.cast_nonneg (α:=ℝ) z]

end A211384AP19
#print axioms A211384AP19.psi_fine
#print axioms A211384AP19.tail_upper
#print axioms A211384AP19.mass
