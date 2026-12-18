import A211384Track21Size

/-!
# Four comparisons above the end of the verified sequence table
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}

theorem aligned_first_size (h : Aligned n p q l V) : 1165710≤q-1 := by
  by_contra! hh
  have h₀ := aligned_small h (by omega : q-1≤1165709)
    (joint_square (m:=5000000) (xs:=[5000000]) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel))
  rw [←h.second] at h₀
  exact bounded _ (by omega) h.bad

set_option maxHeartbeats 140000000 in
theorem aligned_cofactor (h : Aligned n p q l V) (hq : q≤5000001) : l≤7 := by
  have h₀ := aligned_first_size h
  by_contra! hh
  have ht := Nat.mul_le_mul_right q hh
  by_cases h₁ : q-1≤2000000
  · have := aligned_small h h₁ (joint_square (m:=8883000)
      (xs:=[4441500,2961000,1776600,1269000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    omega
  by_cases h₂ : q-1≤2750000
  · have := aligned_small h h₂ (joint_square (m:=13860000)
      (xs:=[4620000,3465000,2772000,1980000])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    omega
  by_cases h₃ : q-1≤3800000
  · have := aligned_small h h₃ (joint_square (m:=18837000)
      (xs:=[3139500,2691000,2354625,2093000,1883700,1449000,1255800])
      (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    omega
  have := aligned_small h (by omega : q-1≤5000000) (joint_square (m:=30030000)
    (xs:=[4290000,3003000,2730000,2502500,2310000])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  omega

end A211384Track20
#print axioms A211384Track20.aligned_first_size
#print axioms A211384Track20.aligned_cofactor
