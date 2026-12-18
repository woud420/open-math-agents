import A211384Track20FirstNext

/-!
# Rounded lower bounds from the two later rows at an overlapping base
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
def lowerAt (U z x : ℕ) := U-U*(a x-a z)/a x

theorem lowerAt_le (hz : z<x) (hs : u*a z≤v*a x) : lowerAt u z x≤v := by
  unfold lowerAt
  by_cases h : v≤u
  · have h₀ := increasing hz
    have h₁ : (u-v)*a x≤u*(a x-a z) := by
      rw [Nat.sub_mul,Nat.mul_sub]
      omega
    exact Nat.sub_le_iff_le_add.mpr (by
      rw [add_comm]
      exact Nat.sub_le_iff_le_add.mp ((Nat.le_div_iff_mul_le (pos x (by omega))).mpr h₁))
  exact (Nat.sub_le ..).trans (le_of_not_ge h)

theorem First.rounded (h : First p q z) (hz : z<x) (hi : 0< i) (hj : 0<y)
    (ho : ¬2∣i ∨ ¬2∣y) (hu : i*y*x<p*q*z)
    (ha : p*z≤ i*x) (hb : q*z≤y*x) :
    lowerAt (mult p z) z x*lowerAt (mult q z) z x< mult (p*q) z ∧
    lowerAt (mult p z) z x*lowerAt (mult q z) z x*a x<a (p*q*z) := by
  have ht := h.hz.trans hz
  have h₁ : lowerAt (mult p z) z x≤ mult i x := lowerAt_le hz
    (by rw [←mult_eq,←mult_eq];exact increasing.monotone ha)
  have h₂ : lowerAt (mult q z) z x≤ mult y x := lowerAt_le hz
    (by rw [←mult_eq,←mult_eq];exact increasing.monotone hb)
  have h₃ := super h.prior hi hj ht ho hu
  rw [mult_eq i x,mult_eq y x,show mult i x*a x*(mult y x*a x)=
    mult i x*mult y x*a x*a x by ring] at h₃
  have h₄ := Nat.le_of_mul_le_mul_right h₃ (pos _ (by omega))
  have h₅ := ((Nat.mul_le_mul_right (a x) (Nat.mul_le_mul h₁ h₂)).trans h₄).trans_lt
    (increasing hu)
  have h₆ := h₅
  rw [mult_eq (p*q)] at h₆
  exact ⟨Nat.lt_of_mul_lt_mul_right (h₆.trans_le
    (Nat.mul_le_mul_left _ (increasing hz).le)),h₅⟩

end A211384Track20
#print axioms A211384Track20.lowerAt_le
#print axioms A211384Track20.First.rounded
