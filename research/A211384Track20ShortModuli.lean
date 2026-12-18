import A211384Track20BlockWindow

/-!
# Simultaneous modulus tests for a binary predecessor in two blocks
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
variable {e : ℕ}

theorem short_moduli (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2) :
    let B := a (d-1)/a (p-1)
    let j := k%e
    M (p+1)^3>a p ∧ ¬d.Prime ∧ 129≤M d ∧ p+1<4*M d^2 ∧
      missing B (2^j)<M d ∧
      (2*M d≤B → 64*2^(e-j)<M d ∧ 2^(e-j)*B<M d^2 ∧ B^2<2^j*M d) := by
  intro B j
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ := (scale_floor hu hp hi).1
  have h₀ := greedy d (by omega)
  have h₁ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel] at h₁
  have h₂ : M (p+1)^3>a p := by
    let D := a (p+1)-a p
    obtain ⟨hD,_,_,hev,_⟩ := block_successor hu hp hi Nat.prime_two hs ha
    rw [ht] at hev
    have h₃ : 1<D^2 := one_lt_pow₀ (by omega) (by decide)
    have h₄ := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<D)
      (by omega : 0<D^2-1)) (hev (by decide))
    have h₅ := increasing (show p<p+1 by omega)
    rw [Nat.mul_sub,mul_one,←pow_succ'] at h₄
    change a (p+1)≤D^3-D at h₄
    exact lt_of_lt_of_le (by omega : a p<D^3) (Nat.pow_le_pow_left h₁ _)
  obtain ⟨hn,hY,hp',_,hz⟩ := short_binary hu hp hi hs ha ht
  have h₃ := (short_pair hu hp hi hs ha ht).1
  have h₄ := Nat.pow_le_pow_left h₀ 2
  refine ⟨h₂,hn,by omega,by omega,h₃.trans_le h₀,?_⟩
  intro hb
  obtain ⟨h₅,h₆,h₇⟩ := hz (by change 2*M d≤a (d-1)/a (p-1) at hb;omega)
  exact ⟨h₅.trans_le h₀,h₆.trans_le h₄,h₇.trans_le (Nat.mul_le_mul_left _ h₀)⟩

end A211384Track20
#print axioms A211384Track20.short_moduli
