import A211384Track20BitParts

/-!
# The increase is large if both the half index and exponent are prime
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
theorem prime_square_jump (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hs : a (2*d-1)=2^k) (hk : k.Prime)
    (hd : d.Prime) :
    2^67+1≤A211384Direct22.rise d ∧
    ∃ e j, a p=2^e ∧ j=k%e ∧ 67≤j ∧ 2*e<k ∧ 126∣k-j := by
  obtain ⟨h₁,_,e,j,ha,hj,ho,h₇,h₈,h₉,ht,_⟩ := prime_square_order hu hp hi hs hk hd
  have h := remainder_floor hk (bit_floor hu hs) h₇ ho h₉ ht
  obtain ⟨f,i,_,hf,ha',hi',_,_,_,_,hr,_⟩ := two_shape hu hp hi hs
  have he : e=f := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective
    (ha.symm.trans ha')
  subst f
  rw [hi',←hj] at hr
  rw [hr]
  exact ⟨Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) 1,e,j,ha,hj,h,hf,h₉⟩

end A211384Track20
#print axioms A211384Track20.prime_square_jump
