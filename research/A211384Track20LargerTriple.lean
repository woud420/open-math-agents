import A211384Track20LargerSeed

/-!
# Covering the tail of the doubling estimate by tripling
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
set_option maxHeartbeats 170000000 in
set_option exponentiation.threshold 2200 in
theorem high_seed_three (hl : 1100000≤x) (hu : x≤1650000) :
    2^637≤ mult 3 x := by
  have h : 2^637*a x<a (3*x) := triCover_sound
    (xs:=[1164999,1380999,1650000]) (by decide +kernel) hl hu
  rw [mult_eq] at h
  exact (Nat.lt_of_mul_lt_mul_right h).le

theorem triple_choose (hm : 1250000≤ m) :
    ∃ x y : ℕ, 1100000≤x ∧ x≤1650000 ∧ 0<y ∧ m≤y*x ∧ 3*(y*x)<4*m := by
  by_cases h : m≤1650000
  · exact ⟨m,1,by omega,h,by decide,by omega,by omega⟩
  by_cases h' : m≤3300000
  · exact ⟨max 1100000 ((m+1)/2),2,by omega,by omega,by decide,by omega,by omega⟩
  exact ⟨1100000,(m-1)/1100000+1,by decide,by decide,by omega,by omega,by omega⟩

theorem high_tail (he : ¬Decrease N) (hm : 1250000≤ m) (hl : 4*m≤N) :
    2^637*a m<a (4*m) := by
  obtain ⟨x,y,hx,hx',hy,ht,h⟩ := triple_choose hm
  have h₁ := mono_product he (by decide : 0<3) (show 1<x by omega) hy
    (.inl (by decide)) (by rw [mul_assoc];omega)
  have h₂ := Nat.mul_le_mul ((high_seed_three hx hx').trans h₁) (increasing.monotone ht)
  rw [←mult_eq] at h₂
  exact h₂.trans_lt (increasing h)

end A211384Track20
#print axioms A211384Track20.high_seed_three
#print axioms A211384Track20.triple_choose
#print axioms A211384Track20.high_tail
