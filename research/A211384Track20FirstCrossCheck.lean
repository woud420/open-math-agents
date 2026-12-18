import A211384Track20FirstCrossShape

/-!
# A verified tripling row and two doubling caps
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19

theorem tripling_row : 2^907≤ mult 3 1610500 := by
  have ht : 2^907*table5 1610500≤readTerm (3*1610500) := by decide +kernel
  rw [table_eq _ (by decide) (by decide),
    readTerm_eq (by decide) (by decide) (by decide +kernel),mult_eq] at ht
  exact Nat.le_of_mul_le_mul_right ht (pos _ (by decide))

theorem binary_cap (hz : 2≤z) (hz' : z≤851234) : mult 2 z≤2^352 := by
  have ht : a (2*z)≤2^352*a z :=
    upperRows_sound (xs:=[72449,232049,377909,516515,582644,687224,740459,757679,817949,851234])
      (by decide +kernel) hz hz'
  rw [mult_eq] at ht
  exact Nat.le_of_mul_le_mul_right ht (pos _ (by omega))

theorem binary_power_cap (hi : 2^(i+1)≤851234) : mult 2 (2^i)≤2^191 := by
  have hh : i≤18 := by
    by_contra! hs
    have h₀ := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 20≤ i+1)
    omega
  have hc : ∀ j : Fin 19, table5 (2*2^j.val)≤2^191*table5 (2^j.val) := by decide +kernel
  have h₀ : 2^i≤262144 := Nat.pow_le_pow_right (by decide : 0<2) hh
  have h₁ := hc ⟨i,by omega⟩
  change table5 (2*2^i)≤2^191*table5 (2^i) at h₁
  rw [table_eq _ (by positivity) (by omega),table_eq _ (by positivity) (by omega),
    mult_eq] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ (pos _ (by positivity))

end A211384Track20
#print axioms A211384Track20.tripling_row
#print axioms A211384Track20.binary_cap
#print axioms A211384Track20.binary_power_cap
