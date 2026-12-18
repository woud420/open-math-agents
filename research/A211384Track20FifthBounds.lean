import A211384Track20FifthReduce

/-!
# The first two residues impose independent size bounds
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
variable {G h W Y F A b c f U S V X : ℕ}

theorem fifth_bounds (hc : 4*c<A) (hc₀ : 0<c) (hm : 7≤ m) (hw : 2≤W)
    (hu : 4*m*W<U) (hs : S=A^2*W) (hg : G=A^2*U) :
    14*(1+c^2*m)<A^2*m ∧
    (S≤1+c^2*m → 56*W^2<U ∧ 256*(c^4*m+c^2+2*S)*W<A^4*U) ∧
    (1+c^2*m=U*q → 56*W<A^2 ∧ 224*(m*q)*W^2<G) := by
  have h₀ : 16*c^2<A^2 := by
    have := Nat.pow_lt_pow_left hc (by decide : 2≠0)
    rwa [mul_pow] at this
  have h₁ := Nat.mul_lt_mul_of_pos_right h₀ (by omega : 0< m)
  have h₂ := hm.trans (Nat.le_mul_of_pos_left m (pow_pos hc₀ 2))
  have h₃ : 14*(1+c^2*m)<A^2*m := by rw [mul_assoc 16] at h₁;omega
  have h₄ := Nat.mul_lt_mul_of_pos_right h₃ (by omega : 0<W)
  refine ⟨h₃,?_,?_⟩
  · intro h
    have h₅ : 14*W< m := Nat.lt_of_mul_lt_mul_left (a:=A^2) (by
      rw [hs] at h
      linarith only [h,h₃])
    have h₆ := Nat.mul_lt_mul_of_pos_right h₅ (by omega : 0<W)
    have h₇ : 256*c^4<A^4 := by
      have := Nat.pow_lt_pow_left hc (by decide : 4≠0)
      rwa [mul_pow] at this
    have h₈ := Nat.mul_lt_mul_of_pos_right h₇ (by omega : 0< m)
    have h₉ := Nat.le_mul_of_pos_left (c^2*m) (pow_pos hc₀ 2)
    rw [←mul_assoc,←pow_add,show 2+2=4 by decide] at h₉
    have h₁₀ := Nat.mul_le_mul_left (c^2) hm
    have h₁₁ : 64*(c^4*m+c^2+2*S)<A^4*m := by
      linarith only [h,h₂,h₈,h₉,h₁₀,Nat.zero_le c,show 0<c^2 by positivity]
    have h₁₂ := Nat.mul_lt_mul_of_pos_right h₁₁ (by omega : 0<W)
    have h₁₃ := Nat.mul_lt_mul_of_pos_left hu (pow_pos (by omega : 0<A) 4)
    constructor
    · linarith only [h₆,hu]
    linarith only [h₁₂,h₁₃]
  intro h
  have h₅ := Nat.mul_lt_mul_of_pos_left hu (pow_pos (by omega : 0<A) 2)
  rw [h] at h₄
  have h₆ : 56*q*W<A^2 := Nat.lt_of_mul_lt_mul_left (a:=U) (by
    linarith only [h₄,h₅])
  have h₇ := Nat.mul_lt_mul_of_pos_right h₆ (show 0<4*m*W by
    have : 0< m := by omega
    have : 0<W := by omega
    positivity)
  have h₈ : 0<q := Nat.pos_of_mul_pos_left (show 0<U*q by omega)
  have h₉ := Nat.le_mul_of_pos_right W h₈
  rw [hg]
  constructor
  · linarith only [h₆,h₉]
  linarith only [h₇,h₅]

end A211384Track20
#print axioms A211384Track20.fifth_bounds
