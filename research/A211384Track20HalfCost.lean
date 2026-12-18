import A211384Track20HalfRow

/-!
# Transferring the square estimate to the doubling quotient at half the shifted prime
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
variable {e j l : ℕ}

theorem half_cost (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2)
    (hq : p=2*q+1) (hj : j=k%e) :
    let R := mult 2 q
    let B := a (d-1)/a (p-1)
    let Y := a d-a (d-1)
    let W := 2^(e-j)
    a q<B ∧ W*B<R*Y ∧ a p*W<R^2*Y ∧ a p*W<R^2*M d ∧
      (Y≤B → W<R) ∧ (R≤2^l → 2^(2*e-j)<2^(2*l)*M d) := by
  intro R B Y W
  obtain ⟨_,h₁,h₂,_⟩ := half_row hp (by have := (scale_floor hu hp hi).1;omega) hi hq
  have h₃ : B^2<2^j*Y := by rw [hj];exact (short_binary_separation hu hp hi hs ha ht).1
  have h₄ : 0<e := by by_contra! hh;rw [show e=0 by omega] at ht; simp at ht
  have h₅ : j<e := hj.trans_lt (Nat.mod_lt k h₄)
  have h₆ : a p=2^j*W := by rw [ha,←pow_add,Nat.add_sub_of_le h₅.le]
  change a p≤B*R at h₂
  have hp₀ := hp.two_le
  have h₇ := mult_lower (by omega : 0<q) 2
  have hR : 0<R := by unfold R;omega
  have h₈ : W*B<R*Y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
    calc
      _ = a p*B := by rw [←mul_assoc,←h₆]
      _ ≤ B*R*B := Nat.mul_le_mul_right _ h₂
      _ = R*B^2 := by ring
      _ < R*(2^j*Y) := Nat.mul_lt_mul_of_pos_left h₃ hR
      _ = _ := by ring
  have h₉ : a p*W<R^2*Y := calc
    _ ≤ B*R*W := Nat.mul_le_mul_right _ h₂
    _ = R*(W*B) := by ring
    _ < R*(R*Y) := Nat.mul_lt_mul_of_pos_left h₈ hR
    _ = _ := by ring
  have hd : 3≤d := by by_contra! h;exact bounded _ (by omega) hu
  have h₁₀ := h₉.trans_le (Nat.mul_le_mul_left _ (greedy d hd))
  refine ⟨h₁,h₈,h₉,h₁₀,fun h => Nat.lt_of_mul_lt_mul_right
    (h₈.trans_le (Nat.mul_le_mul_left _ h)),?_⟩
  intro h
  have h₁₁ := h₁₀.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
  unfold W at h₁₁
  rw [ha,←pow_add,←pow_mul,show e+(e-j)=2*e-j by omega,mul_comm l] at h₁₁
  exact h₁₁

end A211384Track20
#print axioms A211384Track20.half_cost
