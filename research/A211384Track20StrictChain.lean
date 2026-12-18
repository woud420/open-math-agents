import A211384Track20ChainTest

/-!
# Strict growth, including the equality boundary, with no alignment or divisibility at n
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
variable {j e L g b : ℕ}

theorem boundary (hd : 2≤d) (hs : d^(m+2)≤n)
    (hg : g=a d-a (d-1)) (hl : g≤L)
    (hh : (a (d-1)).gcd (a (d^(m+1)))≤L)
    (he : g^(m+2)*a n≤a d^(m+2))
    (hw : L^m≤g^(m+1)) :
    n=d^(m+2) ∧ g=1 ∧ a n=a d^(m+2) := by
  have h₀ := twice_loss hd hg hl hh
  have h₁ := Nat.mul_le_mul_left g hw
  rw [←pow_succ'] at h₁
  have h₂ := (h₀.trans (Nat.mul_le_mul_right _ h₁)).trans
    (Nat.mul_le_mul_left _ (increasing.monotone hs))
  have h₃ := le_antisymm he h₂
  have h₄ := increasing.monotone hs
  have h₅ := h₀.trans (Nat.mul_le_mul_right _ h₁)
  have h₆ : a (d^(m+2))=a n := le_antisymm h₄ (Nat.le_of_mul_le_mul_left
    (he.trans h₅) (Nat.pow_pos (by have := increasing (by omega : d-1<d);omega : 0<g)))
  have h₇ := exact_ratio hd (show 0< m+2 by omega) hg
    (pow_dvd_pow d (Nat.sub_le (m+2) 1)) le_rfl (by rw [h₆,mul_comm,h₃])
  exact ⟨(increasing.injective h₆).symm,by omega,h₆.symm.trans h₇.2⟩

end A211384Track20
#print axioms A211384Track20.boundary
