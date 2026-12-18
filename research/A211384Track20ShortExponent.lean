import A211384Track20ShortCombine

/-!
# An exponential cost in the greedy modulus for a smaller binary exponent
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
variable {e l : ℕ}

theorem modulus_exponent (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2)
    (hl : 3*k+10*l+1≤8*e) :
    let B := a (d-1)/a (p-1)
    2^l*B<a d-a (d-1) ∧ 2^l*B<M d ∧ 2^l*(p+1)<2*M d := by
  intro B
  have hd : 26≤d := by by_contra! h;exact bounded _ (by omega) hu
  have h₁ := (short_binary_separation hu hp hi hs ha ht).2.2.2
  have h₂ := Nat.mod_add_div k e
  rw [ht] at h₂
  have h₃ : 2^l*B<a d-a (d-1) := by
    by_contra! h
    have h₄ := h₁ (2^l) (by positivity) h
    rw [←pow_mul,←pow_mul,show 2*(2:ℕ)^(l*10)=2^(l*10+1) by rw [pow_succ'],←pow_add] at h₄
    have := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp h₄
    omega
  have h₄ := h₃.trans_le (greedy d (by omega))
  have h₅ := Nat.mul_le_mul_left (2^l) (scale_floor hu hp hi).2
  rw [mul_left_comm] at h₅
  exact ⟨h₃,h₄,h₅.trans_lt (Nat.mul_lt_mul_of_pos_left h₄ (by decide))⟩

theorem two_block_alternative (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2) :
    126∣e ∧
    (8*e+15≤3*k ∨
      (2^((8*e-3*k-1)/10)*(a (d-1)/a (p-1))≤M d ∧
        2^((8*e-3*k-1)/10)*(p+1)≤2*M d)) := by
  have h₀ := short_binary_separation hu hp hi hs ha ht
  refine ⟨h₀.2.1,?_⟩
  by_cases h : 3*k+1≤8*e
  · obtain ⟨_,h₁,h₂⟩ := modulus_exponent (l:=(8*e-3*k-1)/10) hu hp hi hs ha ht (by omega)
    exact .inr ⟨h₁.le,h₂.le⟩
  by_cases h₁ : a d-a (d-1)<a (d-1)/a (p-1)
  · exact .inl (h₀.2.2.1 h₁).2.2.2.2.2
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have h₂ := greedy d (by omega)
  have h₃ := (scale_floor hu hp hi).2
  rw [show (8*e-3*k-1)/10=0 by omega,pow_zero,one_mul,one_mul]
  exact .inr (by omega)

end A211384Track20
#print axioms A211384Track20.modulus_exponent
#print axioms A211384Track20.two_block_alternative
