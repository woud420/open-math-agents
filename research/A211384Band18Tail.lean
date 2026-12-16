import A211384Band18Grid
import A211384Band18Cost

/-!
# The five error terms and the remaining logarithmic mass
-/
noncomputable section
namespace A211384Band18
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {z k : ℕ}

def takeSum (z : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Ioc 0 z, (f (z/i):ℝ) * Λ i

theorem takeSum_add (z : ℕ) (f g : ℕ → ℕ) :
    takeSum z (fun n => f n + g n) = takeSum z f + takeSum z g := by
  simp only [takeSum,Nat.cast_add,add_mul,sum_add_distrib]

theorem takeSum_term (z d c : ℕ) (hd : 0<d) :
    takeSum z (fun n => if d≤n then c else 0) = c*ψ (z/d:ℕ) := by
  have h₀ : ψ (z/d:ℕ) = ∑ i ∈ Ioc 0 z, if i≤z/d then Λ i else 0 := by
    rw [psi,Nat.floor_natCast,←sum_filter]
    congr 1
    ext i
    simp only [mem_Ioc,mem_filter]
    have := Nat.div_le_self z d
    omega
  rw [takeSum,h₀,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : d≤z/i ↔ i≤z/d := by
    rw [Nat.le_div_iff_mul_le (mem_Ioc.mp hi).1,Nat.le_div_iff_mul_le hd,mul_comm]
  simp only [he]
  split <;> simp

theorem shortPsi (hz : 10^38 ≤ z) (d : ℕ) (hd : 0<d) (hd' : d ≤ 100000) :
    ψ (z/d:ℕ) ≤ 1079/1000/d*(z:ℝ) := by
  have ht : 10^33 ≤ z/d := by
    rw [Nat.le_div_iff_mul_le hd]
    omega
  apply (A211384SixthBand.upper (x:=(z/d:ℕ)) (by exact_mod_cast ht)).trans
  have hh : (((z/d:ℕ):ℝ)) ≤ (z:ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self z d
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤1079/1000)).trans_eq (by ring)

theorem tail_upper (hz : 10^38 ≤ z) : takeSum z tailCost ≤ 380000*(z:ℝ) := by
  unfold tailCost
  rw [takeSum_add,takeSum_add,takeSum_add,takeSum_add,takeSum_term _ _ _ (by decide),
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide),
    takeSum_term _ _ _ (by decide),takeSum_term _ _ _ (by decide)]
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) z,shortPsi hz 4500 (by decide) (by decide),
    shortPsi hz 15600 (by decide) (by decide),shortPsi hz 18900 (by decide) (by decide),
    shortPsi hz 27300 (by decide) (by decide),shortPsi hz 60000 (by decide) (by decide)]

def prize (z : ℕ) := ∑ i ∈ Ioc 0 z, (allows (z/i) (col i):ℝ)*Λ i

theorem mass (h : window 0 5000) (hz : z=30*common*k) (hx : 10^38≤z) :
    80000*(z:ℝ) ≤ prize z := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := bounds
  have h₅ := cost_lower clean_data (by decide : 0<common) ((by decide : 10^37≤10^38).trans hx)
    hz h₁ h₂ h₃ h₄
  have hu : cost common k z data ≤ takeSum z tailCost + prize z := by
    rw [cost_formula clean_data hz h₁ h₂,takeSum,prize,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (ceiling h _ _) vonMangoldt_nonneg
  push_cast at h₅
  linarith only [h₅,hu,tail_upper hx,Nat.cast_nonneg (α:=ℝ) z]

end A211384Band18
#print axioms A211384Band18.shortPsi
#print axioms A211384Band18.tail_upper
#print axioms A211384Band18.mass
