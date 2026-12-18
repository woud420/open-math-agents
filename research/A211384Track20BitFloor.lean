import A211384Track20PrimeSquareOrder

/-!
# A lower bound for any binary exponent before a bad step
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
set_option exponentiation.threshold 4096

theorem bit_floor (hu : Bad n) (hs : a (n-1)=2^k) : 2048≤k := by
  have hn : 5000000<n := by by_contra! h;exact bounded _ h hu
  have h₁ : (2:ℕ)^2047<seed5 2000 := by decide +kernel
  rw [seed5_eq 2000 (by decide)] at h₁
  have h₂ := increasing.monotone (show 4000000+500*2000≤n-1 by omega)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    ((h₁.trans_le h₂).trans_eq hs)

end A211384Track20
#print axioms A211384Track20.bit_floor
