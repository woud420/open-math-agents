import A211384Track22FiniteGreedyOriginSevenProof

/-!
# Uniform triple packings for the last three deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 900000 in
theorem origin_pack_three_fit
    (hl : 11≤s) (ho : ¬2∣s) (hu : u=19 ∧ s=11 ∧ 23≤v ∧ 29≤w ∨
      u=23 ∧ s≤13 ∧ 29≤v ∧ 31≤w ∨
      u=29 ∧ s≤19 ∧ 31≤v ∧ 37≤w ∨
      u=31 ∧ s≤23 ∧ 37≤v ∧ 41≤w ∨
      u=37 ∧ s≤29 ∧ 41≤v ∧ 43≤w ∨
      u=41 ∧ s≤31 ∧ 43≤v ∧ 47≤w ∨
      u=43 ∧ s≤37 ∧ 47≤v ∧ 53≤w ∨
      u=47 ∧ s≤41 ∧ 53≤v ∧ 59≤w) :
    OriginPackTriple u v w u s := by
  rcases hu with ⟨rfl,hs,hv,hw⟩|⟨rfl,hs,hv,hw⟩|⟨rfl,hs,hv,hw⟩|⟨rfl,hs,hv,hw⟩|
    ⟨rfl,hs,hv,hw⟩|⟨rfl,hs,hv,hw⟩|⟨rfl,hs,hv,hw⟩|⟨rfl,hs,hv,hw⟩
  · exact ⟨7,6,25,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact ⟨7,7,49*s/23+1,3,by decide,by decide,by omega,by decide,by decide,by decide,by omega,
      by decide,by decide,.inr (by decide),by decide,by omega,by omega,
      by have := Nat.mul_le_mul_left (49*s/23+1) hv;rw [Nat.mul_comm _ 29] at this;omega,
      by omega,by omega,by omega⟩
  · by_cases he : s≤15
    · refine ⟨7,7,49*s/29+1,3,by decide,by decide,by omega,by decide,by decide,by decide,
        by omega,by decide,by decide,.inr (by decide),by decide,by omega,by omega,?_,
        by omega,by omega,by omega⟩
      exact lt_of_lt_of_le (by omega : 7*s*7<(49*s/29+1)*31)
        (Nat.mul_le_mul_left _ hv)
    have hx : s=17 ∨ s=19 := by omega
    have h₁ : 4*(2*((49*s+29)/58)+1)<7*s := by rcases hx with rfl|rfl <;> decide
    refine ⟨7,7,2*((49*s+29)/58)+1,4,by decide,by decide,by omega,by decide,by decide,by decide,
      by omega,by decide,by decide,.inl (by omega),by decide,by omega,by omega,?_,
      by omega,by omega,by omega⟩
    exact lt_of_lt_of_le (by omega : 7*s*7<(2*((49*s+29)/58)+1)*31)
      (Nat.mul_le_mul_left _ hv)
  · refine ⟨7,6,2*((42*s+31)/62)+1,4,by decide,by decide,by omega,by decide,by decide,by decide,
      by omega,by decide,by decide,.inl (by omega),by decide,by omega,by omega,?_,
      by omega,by omega,by omega⟩
    exact lt_of_lt_of_le (by omega : 7*s*7<(2*((42*s+31)/62)+1)*37)
      (Nat.mul_le_mul_left _ hv)
  · have h₁ : 5*(49*s/37+1)<7*s := by
      by_cases hv' : 14≤s
      · omega
      have hx : s=11 ∨ s=13 := by omega
      rcases hx with rfl|rfl <;> decide
    refine ⟨7,7,49*s/37+1,5,by decide,by decide,by omega,by decide,by decide,by decide,by omega,
      by decide,by decide,.inr (by decide),by decide,by omega,by omega,?_,by omega,by omega,by omega⟩
    exact lt_of_lt_of_le (by omega : 7*s*7<(49*s/37+1)*37)
      (Nat.mul_le_mul_left _ (by omega))
  · refine ⟨7,7,49*s/41+1,5,by decide,by decide,by omega,by decide,by decide,by decide,by omega,
      by decide,by decide,.inr (by decide),by decide,by omega,by omega,?_,by omega,by omega,by omega⟩
    exact lt_of_lt_of_le (by omega : 7*s*7<(49*s/41+1)*41)
      (Nat.mul_le_mul_left _ (by omega))
  · refine ⟨7,7,49*s/43+1,5,by decide,by decide,by omega,by decide,by decide,by decide,by omega,
      by decide,by decide,.inr (by decide),by decide,by omega,by omega,?_,by omega,by omega,by omega⟩
    exact lt_of_lt_of_le (by omega : 7*s*7<(49*s/43+1)*43)
      (Nat.mul_le_mul_left _ (by omega))
  · refine ⟨7,7,49*s/47+1,5,by decide,by decide,by omega,by decide,by decide,by decide,by omega,
      by decide,by decide,.inr (by decide),by decide,by omega,by omega,?_,by omega,by omega,by omega⟩
    exact lt_of_lt_of_le (by omega : 7*s*7<(49*s/47+1)*47)
      (Nat.mul_le_mul_left _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.origin_pack_three_fit
