import A211384Bit19Upper
import A211384Bit19Grid
import A211384Bit19Cost
import A211384Band18Tail

/-!
# Logarithmic mass on the shorter interval
-/
noncomputable section
namespace A211384Bit19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 (takeSum takeSum_add takeSum_term)
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {z k : ℕ}

theorem psi_fine (hz : 10^39 ≤ z) (d : ℕ) (hd : 0<d) (hd' : d ≤ 2304000) :
    ψ (z/d:ℕ) ≤ 1080/1000/d*(z:ℝ) := by
  have ht : 10^32 ≤ z/d := by
    rw [Nat.le_div_iff_mul_le hd]
    omega
  apply (A211384Bit19.upper32 (x:=(z/d:ℕ)) (by exact_mod_cast ht)).trans
  have hh : (((z/d:ℕ):ℝ)) ≤ (z:ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self z d
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤1080/1000)).trans_eq (by ring)

theorem tail_upper (hz : 10^39 ≤ z) : takeSum z tailCost ≤ 115520*(z:ℝ) := by
  unfold tailCost
  rw [takeSum_add,takeSum_add,takeSum_add,takeSum_add,takeSum_add,takeSum_add,takeSum_add,
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide),
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide),
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide),
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide)]
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) z,
    psi_fine hz 5550 (by decide) (by decide),
    psi_fine hz 5610 (by decide) (by decide),
    psi_fine hz 38400 (by decide) (by decide),
    psi_fine hz 41472 (by decide) (by decide),
    psi_fine hz 57984 (by decide) (by decide),
    psi_fine hz 112128 (by decide) (by decide),
    psi_fine hz 1090176 (by decide) (by decide),
    psi_fine hz 2304000 (by decide) (by decide)]

def prize (z : ℕ) := ∑ i ∈ Ioc 0 z, (allows (z/i) (col i):ℝ)*Λ i

theorem mass (h : Sweep) (hz : z=30*common*k) (hx : 10^39≤z) :
    1500*(z:ℝ) ≤ prize z := by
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

end A211384Bit19
#print axioms A211384Bit19.psi_fine
#print axioms A211384Bit19.tail_upper
#print axioms A211384Bit19.mass
